# Coverage, Climate science, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-climate-science.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: radiation balance, carbon cycle, feedbacks, attribution, carbon budgets. Watches: earth data and ecology impacts.
- Earth science owns present day earth systems and data types. Ecology owns ecosystem impacts. Medicine owns health impacts.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds probability, statistics, and differential equations that this field needs. Physics in Lean holds fluids and thermodynamics starters, per its audit. No checked broad climate library was verified in this run. Numerical climate codes exist outside Lean, and they are not proof libraries.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Energy balance equation for a planet surface.
- Greenhouse gas concentration and forcing terms.
- Carbon stock and flow types with units.
- Atmosphere and ocean state variables.
- Feedback as a signed response function.
- Sea level change as a sum of named parts.
- Ensemble and uncertainty types from Mathlib probability.
- Emission path and cumulative budget definitions.

## Coverage tree, in dependency order
- Part 1: Radiation balance and the greenhouse effect.
- Part 2: Atmosphere structure and circulation.
- Part 3: Ocean circulation and heat transport.
- Part 4: The carbon cycle.
- Part 5: Water vapour, clouds, and feedbacks.
- Part 6: Ice sheets, sea ice, and sea level.
- Part 7: Climate variability: El Nino and modes.
- Part 8: Paleoclimate records and proxies.
- Part 9: Climate models: grids and parameter parts.
- Part 10: Detection and attribution methods.
- Part 11: Emission paths and carbon budgets.
- Part 12: Impacts interfaces, owned with ecology and medicine.
- Part 13: Mitigation and removal accounting.
- Part 14: Uncertainty and ensemble statistics.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-earth-science, Physics in Lean fluids and thermodynamics, lean-chemistry.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
