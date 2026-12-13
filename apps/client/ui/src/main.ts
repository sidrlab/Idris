// SPDX-License-Identifier: MPL-2.0
// Search mode, P1 #71: the screen only. Search is not connected yet, so the
// form must not submit (a submit would reload the page).

const form = document.querySelector<HTMLFormElement>("form.query");
form?.addEventListener("submit", (event) => {
  event.preventDefault();
});
