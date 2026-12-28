// SPDX-License-Identifier: MPL-2.0
// Placeholder icon of the Idris client until a designed one exists: a ring on
// a green square (no font needed). Render and regenerate the icon set with
//   typst compile --format png --ppi 72 icons/source.typ icons/source.png
//   npm run tauri icon src-tauri/icons/source.png  (from apps/client)
#set page(width: 1024pt, height: 1024pt, margin: 0pt, fill: rgb("#1d5c4d"))
#place(center + horizon, circle(radius: 300pt, stroke: 90pt + rgb("#ffffff")))
