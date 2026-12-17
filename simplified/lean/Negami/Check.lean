import Negami.Euler

namespace Negami
set_option autoImplicit false

def verifyAt (a : Input) (u : Stage) : Bool :=
  let r := makeRates u a.prices
  let g := makeNetwork u.pal r a.quota
  checkPrices u r g && checkNet g

def verify (src : String) : Bool :=
  match decode src with
  | none => false
  | some a =>
    match iterate initial a.rules with
    | none => false
    | some v => verifyAt a v

/-- A successful computation rules out every diagram satisfying
the incidence, frame, record and counting conditions. -/
theorem sound (src : String) (ok : verify src = true) {X : Type} (D : Diagram X) :
    ¬Legal D := by
  intro h
  unfold verify at ok
  split at ok
  · contradiction
  · rename_i input _
    split at ok
    · contradiction
    · rename_i u eq
      obtain ⟨f,rep⟩ := iterate_ok h (initial_ok D h) eq
      simp only [verifyAt, Bool.and_eq_true] at ok
      exact excludes h rep ok.1 ok.2

end Negami
