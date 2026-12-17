import Lib.Adelic.AutomorphicForms.PAdicGauge

/-!
# Integral representatives for the marked and dual lattices

Weak approximation is used once per class, for the two lattices at
the same time. The rational left action does not change the gauge.
This argument adapts Axiom Math, New/UpperBound/Divisibility/ColengthAtLevel.lean,
lines 151–159 and 186–212, revision c578e9b1 (Apache 2.0).
-/
noncomputable section
open New New.Space New.Gf NumberField Matrix
namespace Colmez.Terminal
variable {E R : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    {N : ℕ} [Fact N.Prime] (K : Subgroup (Gf E R)) (b D : Gf E R)

theorem simultaneous_rep (N : ℕ) [Fact N.Prime] (c : Gf E R) :
    ∃ γ : U (stdSpace E R).J, stdEmbFin γ * c * (b * D⁻¹) ∈ integralAbove R N ∧
      D⁻¹ * (stdEmbFin γ * c * b) ∈ integralAbove R N := by
  simpa [mul_assoc] using exists_mul_mem_integralAbove N (c * (b * D⁻¹)) D⁻¹

variable [PadicPlace N] {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

set_option maxHeartbeats 800000 in
theorem gauge_of_classes (hk : ∀ k : K, b⁻¹ * k.val * b ∈ integralAbove R N)
    (γ : Gf E R → U (stdSpace E R).J)
    (hr : ∀ c, D⁻¹ * (stdEmbFin (γ c) * c * b) ∈ integralAbove R N)
    {φ : AlgForm R κ e} (hφ : φ ∈ levelSpace (algFormRep κ e) K)
    (he : ∀ c : StdClasses K, weylGauge κ e D (φ.val (stdEmbFin (γ c.out) * c.out)) ≤ 1) :
    GaugeLe b 1 φ := by
  intro x
  obtain ⟨c,δ,k,rfl⟩ : ∃ (c : StdClasses K) (δ : U (stdSpace E R).J)
      (k : K), x = stdEmbFin δ * c.out * k :=
    exists_eq_map_mul_rep_mul stdEmbFin K Quotient.out_eq x
  let r := stdEmbFin (γ c.out) * c.out
  have hp : D⁻¹ * (r * (k.val * b)) ∈ integralAbove R N := by
    simpa [r,mul_assoc] using mul_mem (hr c.out) (hk k)
  have hl : φ.val (stdEmbFin δ * c.out * k) =
      (stdSpace E R).weightRep κ e δ (φ.val c.out) := by
    have h : algFormRep κ e k.val φ = φ := by simpa using hφ k
    exact (congrArg (fun ψ : AlgForm R κ e => ψ.val (stdEmbFin δ * c.out)) h).trans
      (φ.prop.2 δ c.out)
  have hu : φ.val r = (stdSpace E R).weightRep κ e (γ c.out) (φ.val c.out) :=
    φ.prop.2 _ _
  calc
    _ = weylGauge κ e (r * (k.val * b)) (φ.val r) := by
      rw [hl,hu,show r = stdEmbFin (γ c.out) * c.out from rfl,
        mul_assoc,mul_assoc,mul_assoc,weylGauge_embFin,weylGauge_embFin]
    _ = weylGauge κ e D (φ.val r) := by
      rw [← weylGauge_mul_of_mem_integralAbove D hp,mul_inv_cancel_left]
    _ ≤ 1 := he c

end Colmez.Terminal
