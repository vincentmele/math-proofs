/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `FCG_Data_Nat_Prime_Composite`, Prove2Me definition 207a3354-0299-58ac-ac7b-d6da4e3d80bd
  https://prove2.me/api/v1/definitions/207a3354-0299-58ac-ac7b-d6da4e3d80bd
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Meshaal Alenezi, published 2026-12-19 20:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-19 20:31 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/



abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime
