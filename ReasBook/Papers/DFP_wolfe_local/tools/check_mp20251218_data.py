"""Independent checks for the Section 5 archive. Requires numpy, scipy and h5py.

Run python3 check_mp20251218_data.py DFP-Section5-data.zip > section5.json
Release https://github.com/bqliu815/DFP-Counterexample/releases/tag/section5-data-20261217
"""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO, StringIO
import json
from math import comb, pi, sqrt
from pathlib import Path
from zipfile import ZipFile

import h5py
import numpy as np
from scipy.spatial import cKDTree


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    digest = '0fce6f48841775e04e19943633468c660321797e7de85da2b6101726d86c4719'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Archive of the original Section 5 data")
    source = parser.parse_args().source
    assert sha256(source.read_bytes()).hexdigest() == digest
    archive = ZipFile(source)
    folder = 'DFP-Section5-data/'

    def read(name):
        return archive.read(folder + name)

    listed = {}
    for line in read('SHA256SUMS').decode().splitlines():
        ref, name = line.split(maxsplit=1)
        assert sha256(read(name)).hexdigest() == ref, name
        listed[name] = ref
    assert sorted(folder + n for n in [*listed, 'SHA256SUMS']) == sorted(archive.namelist())

    with h5py.File(BytesIO(read('matched_finite.mat')), 'r') as stream:
        data = stream['fixedData'][:]
    with h5py.File(BytesIO(read('geometry.mat')), 'r') as stream:
        geometry = stream['geometry']
        tau, theta, radius, zeta, turns = (geometry[key][0] for key in ['tau', 'theta', 'r', 'zeta', 'delta'])
        assert np.array_equal(data[:2], geometry['x'][:])
        assert np.array_equal(data[2:4], (zeta - 1) * data[:2])
        assert all(np.all(geometry[key][:] > 0) for key in ['alpha', 'pTq', 'scaledMinEig'])
        matrices = geometry['normalized'][:]
        assert np.all(matrices > 0)
        assert np.all(matrices[0] * matrices[2] > matrices[1] ** 2)
        assert np.max(np.abs(np.diff(theta) - turns)) < 5e-14
        assert abs(geometry['cycles'][0, 0] - 100000) == 0
    assert data.shape == (5, 200001) and np.isfinite(data).all()
    assert len(tau) == 100001 and tau[0] == 2 ** -10 and tau[-1] > 0 and np.all(np.diff(tau) < 0)
    assert len(radius) == 200001 and radius[-1] == 1 and np.all(np.diff(radius) < 0)
    assert turns.min() > 0 and turns.max() < pi
    assert round(theta[-1] / (2 * pi), 4) == 18.4225 and round(radius[0], 6) == 1.074367
    assert round(tau[-1] * 1e4, 5) == 3.92062

    # Lift all five stored binary64 rows to a common dyadic denominator.
    exp = max(float(t).as_integer_ratio()[1].bit_length() - 1 for t in data.flat)

    def dyadic(t):
        num, den = float(t).as_integer_ratio()
        return num << (exp - (den.bit_length() - 1))

    sites = [tuple(map(dyadic, col)) for col in data.T]
    assert all(q[4] > 0 for q in sites)
    # Outside the nine cells the distance is at least width. For every point
    # we also find a neighbor strictly closer than width, proving global minimality.
    width = 3 * max(q[4] for q in sites)
    grid = {}
    nearest2 = [width ** 2] * len(sites)
    pairs = 0
    worst = (0, 1, -1)
    for k, (x, y, a, b, s) in enumerate(sites):
        c, d = x // width, y // width
        aa = a * a + b * b
        assert 100000 ** 2 * aa <= 7813 ** 2 * s ** 2
        if aa * worst[1] > worst[0] * s ** 2:
            worst = aa, s ** 2, k
        for u in (c - 1, c, c + 1):
            for v in (d - 1, d, d + 1):
                for j in grid.get((u, v), ()):
                    X, Y, _, _, S = sites[j]
                    dsq = (x - X) ** 2 + (y - Y) ** 2
                    assert dsq > (2 * max(s, S)) ** 2
                    nearest2[k] = min(nearest2[k], dsq)
                    nearest2[j] = min(nearest2[j], dsq)
                    pairs += 1
        grid.setdefault((c, d), []).append(k)
    for (_, _, a, b, s), dsq in zip(sites, nearest2):
        assert 0 < dsq < width ** 2
        # Also check the squared inequality with the ideal radius (2/5)d_min.
        assert 250000 ** 2 * (a * a + b * b) <= 7813 ** 2 * dsq
        # Account for the rounding of the stored radius.
        assert abs(25 * s ** 2 - 4 * dsq) * 10 ** 13 <= 4 * dsq

    # At each center the interpolant has f = |x|² / 2 and gradient x + a.
    # Ratios are compared by cross multiplication, before any decimal display.
    armijo = (1, 1)
    curvature = (0, 1)
    for q, Q in zip(sites, sites[1:]):
        x, y, a, b, _ = q
        X, Y, A, B, _ = Q
        dx, dy = X - x, Y - y
        descent = -(x + a) * dx - (y + b) * dy
        drop2 = x * x + y * y - X * X - Y * Y
        second = abs((X + A) * dx + (Y + B) * dy)
        assert descent > 0 and 2 * drop2 > descent and 2 * second < descent
        if drop2 * armijo[1] < 2 * descent * armijo[0]:
            armijo = drop2, 2 * descent
        if second * curvature[1] > descent * curvature[0]:
            curvature = second, descent
    assert round(armijo[0] / armijo[1], 8) == 0.62499972
    assert round(curvature[0] / curvature[1], 8) == 0.40005150

    # Exact Bernstein conversion on the four equal panels in z.
    # B = -45 z²(1-z)². A = 2B + (z + 1/2) dB/dz.
    B = list(map(F, [0, 0, -45, 90, -45, 0]))
    A = [(j + 2) * B[j] + (j + 1) * B[j + 1] / 2 for j in range(5)]
    poly = [F(0)] * 9
    for j in range(5):
        for k in range(5):
            poly[j+k] += A[j] * A[k] + B[j] * B[k]
    panels = []
    for panel in range(4):
        power = [sum(poly[j] * comb(j, k) * panel ** (j-k) / 4 ** j for j in range(k, 9))
                 for k in range(9)]
        panels.append(max(sum(power[k] * comb(i, k) / comb(8, k) for k in range(i + 1))
                          for i in range(9)))
    assert max(panels) == F(3152925, 28672)
    assert max(max(panels), 2 * F(45, 16) ** 2) < F(21, 2) ** 2
    bound = F(21, 2) * F(7813, 100000)
    assert bound == F(164073, 200000)

    # Numerical cross-check only. Disjoint support and the strict separation
    # above let us evaluate the interpolant from the closest site.
    tree = cKDTree(data[:2].T)
    traces = {}
    for method, steps in [('dfp', 5000), ('bfgs', 24)]:
        rows = list(csv.DictReader(StringIO(read(method + '.csv').decode())))
        assert [int(row['iteration']) for row in rows] == list(range(steps + 1))
        points = np.array([[float(row['x1']), float(row['x2'])] for row in rows])
        distance, idx = tree.query(points)
        disp = points - data[:2, idx].T
        coeff = data[2:4, idx].T
        scale = data[4, idx]
        z = np.clip((3 * distance / scale - 1) / 2, 0, 1)
        chi = 1 - 10 * z ** 3 + 15 * z ** 4 - 6 * z ** 5
        slope = -45 * z ** 2 * (1 - z) ** 2
        dot = (coeff * disp).sum(axis=1)
        values = (points * points).sum(axis=1) / 2 + chi * dot
        grad = points + chi[:, None] * coeff
        nz = distance > 0
        grad[nz] += (slope[nz] * dot[nz] / (scale[nz] * distance[nz]))[:, None] * disp[nz]
        norms = np.linalg.norm(grad, axis=1)
        dval = float(np.max(abs(values - [float(row['function_value']) for row in rows])))
        dnorm = float(np.max(abs(norms - [float(row['gradient_norm']) for row in rows])))
        assert dval < 1e-12 and dnorm < 1e-12
        if method == 'dfp':
            assert norms.min() > 1.0708 and round(norms[-1], 6) == 1.070916
        else:
            assert round(norms[-1] * 1e12, 2) == 1.12 and norms[:-1].min() > 1e-10
        traces[method] = dict(iterations=steps, min_norm=float(norms.min()), last_norm=float(norms[-1]),
                              max_value_error=dval, max_norm_error=dnorm)
    print(json.dumps(dict(
        release='https://github.com/bqliu815/DFP-Counterexample/releases/tag/section5-data-20261217',
        archive_sha256=digest, checked_files=len(listed), sites_sha256=listed['matched_finite.mat'],
        scope='Independent data audit. Stored binary coordinates, corrections and radii are exact '
              'dyadics here. The audit does not identify them with the exact real orbit in Lean.',
        exact=dict(sites=len(sites), common_denominator_exponent=exp, candidate_pairs=pairs,
                   disjoint_disks=True, pairwise_coefficient_bound=True,
                   coefficient_max_index=worst[2], coefficient_upper='7813/100000',
                   bernstein_panel_maxima=list(map(str, panels)), hessian_perturbation=str(bound),
                   hessian_interval=[str(1-bound), str(1+bound)], strong_wolfe_steps=len(sites)-1,
                   armijo_floor='1/4', absolute_curvature_ceiling='1/2'),
        decimal_display=dict(max_coefficient=sqrt(worst[0]/worst[1]),
                             min_armijo=armijo[0]/armijo[1], max_absolute_curvature=curvature[0]/curvature[1]),
        numerical=dict(cycles=len(tau)-1, strictly_decreasing_scale=True, tau_end=float(tau[-1]),
                       revolutions=float(theta[-1]/(2*pi)), traces=traces)), indent=2))


if __name__ == '__main__':
    main()
