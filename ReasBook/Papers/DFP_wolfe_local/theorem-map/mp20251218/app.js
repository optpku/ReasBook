// The two MP manuscripts share a schema and a standalone reader.
// ReasBook's release SDK can replace this entry with its shared reader.
const leanView = new URLSearchParams(location.search).get("view") === "lean";
document.getElementById(leanView ? "leanViewLink" : "paperViewLink")
  .setAttribute("aria-current", "page");
const reader = document.createElement("script");
reader.src = "../mp20251124/app.js";
document.body.appendChild(reader);
