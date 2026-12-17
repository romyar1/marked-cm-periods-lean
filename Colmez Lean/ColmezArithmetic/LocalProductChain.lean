import ColmezArithmetic.LocalChain
import ColmezArithmetic.LocalPathSpan

/-!
# Finite support for the local chain

At each edge it suffices to realize simultaneously any finite list
of generators. Only lists indexed by the support of one scalar
expansion are used.
-/
noncomputable section
open New SharedLean Finset
open scoped Classical
namespace Colmez.Local
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {I : Type} [Fintype I] [DecidableEq I]
    {p : Nat.Primes} (η : ℂ ≃+* PadicAlgCl p.val)
    (w : ImageWindow) (r : ℕ) (hr : w.m = r) (A : ℕ → Set ℂ)
    (P : ∀ {I' : Type} [Fintype I'] [DecidableEq I'], (I' ≃ I) → Family I' p.val → Prop)

include hr in
theorem chain_of_product {z : ℂ}
    (hz : letI : PadicPlace p.val := ⟨complexToCp η⟩
          z ∈ productSpan (embValRing (p := p.val)).toSubring A r)
    (hF : ∀ (i : Fin r) (J : Type) [Fintype J] (u : J → ℂ), (∀ j, u j ∈ A i) →
      ∃ L : Family I p.val, P (Equiv.refl I) L ∧ ∀ j, L.Represents (η (u j))) :
    ∃ (d : Chain w p (η z)) (e : d.I ≃ I), ∀ i, P e (d.L i) := by
  let : PadicPlace p.val := ⟨complexToCp η⟩
  obtain ⟨s,c,he⟩ := productSpan.expansion hz
  choose L hL hjet using fun i : Fin r =>
    hF i (↥s) (fun v => (v.val i).val) (fun v => (v.val i).property)
  let d : Chain w p (η z) := {
    I := I
    length := r
    edges := hr
    L := L
    T := ↥s
    terms := univ
    coeff := fun v => η (c v.val)
    entry := fun v i => η ((v.val i).val)
    integral_coeff := by
      intro v _
      have h : ‖complexToCp η (c v.val)‖ ≤ 1 := (c v.val).property
      simpa [complexToCp] using h
    jets := fun v _ i => hjet i v
    expansion := by
      rw [he,map_sum,← Finset.sum_attach]
      simp [Finset.univ_eq_attach,map_prod]
  }
  exact ⟨d,Equiv.refl I,hL⟩

end Colmez.Local
