/-
Copyright 2026 Eonwoo Yoo.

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
module

public import BurningPath.Defs
public import BurningPath.Proof

@[expose] public section

namespace BurningNumberConjecture

/--
**Paths attain the conjectured bound** (Bonato–Janssen–Roshanbin [BJR16]).

The burning number of the path on `n ≥ 1` vertices is exactly `⌈√n⌉`.
-/
theorem burning_number_conjecture.variants.path (n : ℕ) (hn : 1 ≤ n) :
    burningNumber (SimpleGraph.pathGraph n) = ⌈Real.sqrt n⌉₊ :=
  BurningPathProof.burning_number_path n hn

end BurningNumberConjecture
