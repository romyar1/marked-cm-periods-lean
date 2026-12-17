import ColmezArithmetic.TerminalPathMap

/-!
# Composition of integral jet maps at the class representatives

Every step is tested in the ordinary gauge, before putting the
Schrödinger function in its adapted basis. The marked level at the
source enters just once.
-/
noncomputable section
open New New.Kernel NumberField Finset
open scoped Classical
namespace Colmez.LiftSum

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))


variable {N : ℕ} [Fact N.Prime] [PadicPlace N]

def UnitJet (i : ℕ) (d : S i) : Prop :=
  ∀ (g : Gf E (n i)) (h : Gf E (n (i+1))) (v : WeylIndex (n i) κ → ℂ),
    weylGauge (p := N) κ (e i) g v ≤ 1 →
    weylGauge (p := N) κ (e (i+1)) h ((k i).jetMap ((k i).ω (g,h) d) v) ≤ 1

theorem based_unit (i : ℕ) {d : S i} (hd : UnitJet (N := N) k i d)
    (g : Gf E (n i)) (h : Gf E (n (i+1)))
    (u : Gf E (n i)) (w : Gf E (n (i+1))) (v : WeylIndex (n i) κ → ℂ)
    (hv : weylGauge (p := N) κ (e i) (u * g) v ≤ 1) :
    weylGauge (p := N) κ (e (i+1)) (w * h)
      ((k i).jetMap ((k i).ω (u,w) ((k i).ω (g,h) d)) v) ≤ 1 := by
  rw [Kernel.omega_omega, Prod.mk_mul_mk]
  exact hd (u*g) (w*h) v hv

variable (g : ∀ i, Gf E (n i)) (f : ∀ i, S i) (φ : AlgForm (n 0) κ (e 0))

theorem path_gauge (hφ : GaugeLe (p := N) (g 0) 1 φ) (q : ∀ i, Gf E (n i)) (r : ℕ)
    (hf : ∀ i < r, UnitJet (N := N) k i (f i)) :
    weylGauge (p := N) κ (e r) (q r * g r)
      (path k (fun i => (k i).ω (g i, g (i+1)) (f i)) φ q r) ≤ 1 := by
  unfold path
  induction r with
  | zero =>
    rw [compUpTo_zero_apply]
    exact hφ (q 0)
  | succ r ih =>
    rw [compUpTo_succ_apply]
    exact based_unit k r (hf r r.lt_succ_self) _ _ _ _ _ (ih (fun i hi => hf i (by omega)))

end Colmez.LiftSum
