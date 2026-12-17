import ColmezArithmetic.NewmanCharacters

/-!
# Analytic hypotheses on individual odd Artin functions

An Artin function is prescribed by an absolutely convergent series of
traces in the open half-plane. We assume its regular, nonzero continuation
at every point on the boundary and use its logarithmic derivative as the
corresponding character value of the functional.
-/

noncomputable section
open SharedLean.CM Filter Topology Module
open scoped Classical
namespace Colmez
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : FrobeniusData G} (hD : D.Normalizes)

/-- The logarithm coefficient specified solely by Frobenius traces. -/
def frobeniusLogCoeff (D : FrobeniusData G) (hD : D.Normalizes)
    (ρ : Representation ℂ G V) (n : ℕ) : ℂ :=
  if hn : IsPrimePow n then
    let p := n.minFac
    let h := Nat.log p n
    have hp : p.Prime := Nat.minFac_prime hn.ne_one
    LinearMap.trace ℂ _ (inertiaFrob ρ (D.inertia p) (hD p hp) ^ h) / h
  else 0

theorem frobeniusLogCoeff_eq (ρ : Representation ℂ G V) :
    frobeniusLogCoeff D hD ρ = artinLogCoeff (D.coeff ρ.character) := by
  funext n
  by_cases hn : IsPrimePow n
  · simp only [frobeniusLogCoeff, hn, dite_true, artinLogCoeff, ite_true, FrobeniusData.coeff]
    rw [inertiaMean_eq_trace ρ _ (hD _ (Nat.minFac_prime hn.ne_one))]
  simp [frobeniusLogCoeff, hn, artinLogCoeff]

/-- The assumptions on a single irreducible function. Only the germ of
the logarithmic derivative in the closed half-plane is identified. -/
structure ArtinContinuation (hD : D.Normalizes) (Z : ℂ → Functional G)
    (ρ : Representation ℂ G V) (L : ℂ → ℂ) : Prop where
  expansion : ∀ s : ℂ, 1 < s.re →
    L s = Complex.exp (LSeries (frobeniusLogCoeff D hD ρ) s)
  boundary : ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ L s ∧ L s ≠ 0
  logarithmic : ∀ s : ℂ, 1 ≤ s.re →
    (fun z => Z z ρ.character) =ᶠ[𝓝 s] (fun z => deriv L z / L z)

/-- The two conditions to which Newman's theorem applies. -/
def ArtinRegular (D : FrobeniusData G) (Z : ℂ → Functional G) (u : G → ℂ) : Prop :=
  (∀ s : ℂ, s.re = 1 → AnalyticAt ℂ (fun z => Z z u) s) ∧
  ∀ (s : ℂ) (hs : 1 < s.re), D.eulerFunctional hs u = -Z s u

theorem ArtinContinuation.regular {hD : D.Normalizes} {Z : ℂ → Functional G}
    {ρ : Representation ℂ G V} {L : ℂ → ℂ} (h : ArtinContinuation hD Z ρ L) :
    ArtinRegular D Z ρ.character := by
  constructor
  · intro s hs
    obtain ⟨ha, hn⟩ := h.boundary s hs
    exact (ha.deriv.div ha hn).congr (h.logarithmic s hs.ge).symm
  · intro s hs
    have he (z : ℂ) (hz : 1 < z.re) : L z = D.artinExp ρ.character z := by
      rw [h.expansion _ hz, frobeniusLogCoeff_eq, FrobeniusData.artinExp]
    rw [(h.logarithmic s hs.le).eq_of_nhds, D.logDeriv_of_eq_artinExp he hs, neg_neg]

theorem newman_of_odd_artin (c : Conjugation G) {Z : ℂ → Functional G}
    (h : ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
      ρ.IsIrreducible → ρ c.val = -1 → ∃ L, ArtinContinuation hD Z ρ L)
    (S : c.CMType) (τ : G) : NewmanEstimates D S.val τ Z := by
  have hu : IsClass (marked S.val τ : G → ℂ) := av_class _
  have h' : ArtinRegular D Z (oddPart (marked S.val τ)) := by
    refine odd_class_induction c (P := ArtinRegular D Z) ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [ArtinRegular, map_zero, neg_zero]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ => trivial⟩
    · intro u v hu hv
      constructor
      · intro s hs
        simp only [map_add]
        exact (hu.1 s hs).fun_add (hv.1 s hs)
      · intro s hs
        rw [map_add, map_add, hu.2 _ hs, hv.2 _ hs, neg_add]
    · intro a u hu
      constructor
      · intro s hs
        simp only [map_smul]
        exact analyticAt_const.fun_smul (hu.1 s hs)
      · intro s hs
        rw [map_smul, map_smul, hu.2 _ hs, smul_neg]
    · intro n ρ hi ho
      obtain ⟨L, hL⟩ := h n ρ hi ho
      exact hL.regular
    · intro s g
      simp only [oddPart, Pi.sub_apply, Pi.smul_apply, hu s g, Pi.one_apply]
    · intro g
      simp only [oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      linear_combination 2 * c.marked_pair S τ g
  exact ⟨h'.1, h'.2⟩

end Colmez
