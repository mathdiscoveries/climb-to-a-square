/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare
public import ClimbToSquare.PaperDraft2

/-!
# Palomar Solution Surface for `ClimbToSquare`

Direct pure-kernel re-export of `ClimbToSquare` and `ClimbToSquare.PaperDraft2`,
proving all 34 compared headline theorems in `Challenge.lean` (`comparator.json`)
unconditionally with zero `sorry`, zero `native_decide`, and standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.
-/
