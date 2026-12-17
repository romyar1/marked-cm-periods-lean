import ColmezArithmetic.WeylStack
import ColmezArithmetic.StageColumns

/-!
# Terminal branching and class sums at the actual levels

Choose integral Gaussian generators in the bottom field and extend
them into the cyclotomic stage. One integral branching matrix works
for all conjugates, evaluation points and columns.
-/
noncomputable section
open New NumberField SharedLean.CM Finset Matrix Module Real
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)

theorem generators :
    ∃ z w : 𝓞 s.L, z * star z = ((l.p₀ * l.p₁ : ℕ) : 𝓞 s.L) ∧ w * star w = l.N := by
  let := a.t
  obtain ⟨z, w, hz, hw⟩ := l.gaussian_generators a.refined.four_dvd a.refined.three_dvd
    a.data.gaussian
  have h (u : 𝓞 a.F) (n : ℕ) (hu : u * star u = n) :
      algebraMap (𝓞 a.F) (𝓞 s.L) u * star (algebraMap (𝓞 a.F) (𝓞 s.L) u) = n := by
    rw [← map_natCast (algebraMap (𝓞 a.F) (𝓞 s.L)), ← hu, map_mul]
    congr 1
    apply RingOfIntegers.ext
    exact (map_star_CM (algebraMap a.F s.L) (u : a.F)).symm
  exact ⟨_, _, h z _ hz, h w _ hw⟩

abbrev EndRows (x : ℕ) := Fin (rankMax x - 1)
abbrev Output := WeylIndex (EndRows x) (s.diagram hx).output
abbrev Input (r : ℕ) := WeylIndex (Rows x r) (s.diagram hx).input

def lastRow : EndRows x ⊕ Unit ≃ Rows x (s.diagram hx).m :=
  Fintype.equivOfCardEq (by
    refine (Fintype.card_sum (α := EndRows x) (β := Unit)).trans ?_
    rw [(s.grid hx).1]
    have hk := (k_bounds (by omega : 4 ≤ x)).1
    refine (congrArg₂ Nat.add (Fintype.card_fin (rankMax x - 1)) Fintype.card_unit).trans ?_
    refine Eq.trans ?_ (Fintype.card_fin _).symm
    exact Nat.sub_add_cancel (show 1 ≤ rankMax x by unfold rankMax; omega))

/-- Source character and the integrated levels. -/
structure LevelsData where
  L : ∀ r, Subgroup (Gf s.L (Rows x r))
  [classes : ∀ r, Fintype (StdClasses (L r))]
  contains : ∀ r < m x, principalLevel (Rows x r) (↑(l.p₀ * l.p₁ * l.N : ℕ) : 𝓞 s.L) ≤ L r
  χ : L 0 →* ℂ

attribute [local instance] LevelsData.classes
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩
variable (d : s.LevelsData l)

abbrev sourceSpace := levelSpace
  (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)) (d.L 0) d.χ

abbrev Summands (Z : Type) :=
  Arch.Terms (Rows x) (InfinitePlace s.L) d.L Z (s.diagram hx).m l.N

structure Branch where
  z : 𝓞 s.L
  aux : 𝓞 s.L
  norm : z * star z = l.N
  aux_norm : aux * star aux = ((l.p₀ * l.p₁ : ℕ) : 𝓞 s.L)
  B : Matrix (s.Output hx) (s.Input hx (s.diagram hx).m) ℤ
  spans : SpansBranchingMaps (fun _ : InfinitePlace s.L => s.lastRow hx)
    (s.diagram hx).twist (s.diagram hx).twist (B.map (Int.cast : ℤ → ℂ))

variable (b₀ : s.Branch hx l)

/-- The level is defined by the primes dividing z. The weight acts
at the conjugate embedding, so restriction uses the conjugate factor. -/
def Branch.restrictionFactor {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} (b : s.Branch hx l) : 𝓞 s.L := star b.z

theorem Branch.restriction_norm {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} (b : s.Branch hx l) :
    b.restrictionFactor * star b.restrictionFactor = l.N := by
  rw [restrictionFactor,star_star,mul_comm,b.norm]

def term (ρ : ℂ →+* ℂ) (v : s.Input hx (s.diagram hx).m → ℂ) :=
  (s.diagram hx).term (Rows x) b₀.B ρ b₀.restrictionFactor v

/-- Only pointwise data occur in the premises. The sum has a term
for each external displacement, each gluing index and each tuple
of level classes. -/
def ClassBound : Prop :=
  ∀ (P Z : Type) [Fintype P] [Fintype Z] (ρ : ℂ →+* ℂ) (sq : ℝ) (c : ℕ → ℝ)
    (ψ : Z → ℂ) (ξ : P → s.Summands hx l d Z → ∀ r, s.Input hx r → ℂ),
    sq = ∑ p, weylNormSq (∑ t : s.Summands hx l d Z,
      ψ t.1 • s.term hx l b₀ ρ (ξ p t (s.diagram hx).m)) →
    Fintype.card P ≤ finrank ℂ (s.sourceSpace hx l d) →
    (∑ u, ‖ψ u‖) ≤ ((l.p₀ * l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2) →
    (∀ p t, √(weylNormSq (ρ ∘ ξ p t 0)) ≤ exp (s.sourceCost / 2)) →
    (∀ p t r, r < m x → √(weylNormSq (ρ ∘ ξ p t (r + 1))) ≤
      exp (c r / 2) * √(weylNormSq (ρ ∘ ξ p t r))) →
    Nonempty (Arch.Expansion sq (m x) c (s.stackCost l) (s.coeffCost l)
      s.sourceCost (s.branchCost hx l) ((Scales.A x : ℝ) * Scales.a a.Q x * log l.N))

set_option maxHeartbeats 900000 in
theorem exists_common_branch (h : Scales.D x * Scales.A x = T x) :
    ∃ b₀ : s.Branch hx l, (s.diagram hx).Equivariant (s.lastRow hx) b₀.B ∧
      ∀ d : s.LevelsData l, s.ClassBound hx l d b₀ := by
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  have : NeZero (modulus (a := a) (x := x)) :=
    ⟨Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero a.F)) (q_pos a.Q_pos x).ne'⟩
  have : NeZero (l.p₀ * l.p₁) := ⟨Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero⟩
  have : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩
  obtain ⟨u, z, hu, hz⟩ := s.generators l
  have hz' : (z : s.L) * star (z : s.L) = l.N := by
    rw [← coe_star_ringOfIntegers]
    change ((z * star z : 𝓞 s.L) : s.L) = _
    rw [hz]
    simp
  have hd : (↑(modulus (a := a) (x := x)) : 𝓞 s.L) ∈ differentIdeal ℤ (𝓞 s.L) :=
    stage_different a.F s.L (n := q a.Q x)
  have hm := (s.grid hx).1
  obtain ⟨B, heq, hB, hb⟩ := (s.diagram hx).exists_common_expansion (Rows x) (InfinitePlace s.L)
    (s.grid hx).2 (s.row_rank hx) (s.lastRow hx) (M := l.p₀ * l.p₁) (N := l.N)
    hd le_rfl ((star z : 𝓞 s.L) : s.L) (by
      rw [coe_star_ringOfIntegers,star_star,mul_comm]
      exact hz')
  refine ⟨⟨z, u, hz, hu, B, hB⟩, heq, ?_⟩
  intro d P Z _ _ ρ sq c ψ ξ hs hp hc h₀ he
  have hc' : (∑ u, ‖ψ u‖) ≤ ((l.p₀ * l.p₁ : ℕ) : ℝ) ^
      (3 * s.f * (s.diagram hx).m * Fintype.card (Rows x (s.diagram hx).m) ^ 2) := by
    rw [hm, Fintype.card_fin]
    exact hc
  have ht := hb d.L (fun r hr => d.contains r (hr.trans_eq hm)) d.χ P Z ρ sq s.sourceCost c ψ ξ hs hp hc'
    h₀ (fun p t r hr => he p t r (hr.trans_eq hm))
  have hmarks : (s.diagram hx).marks.card = Scales.A x := s.long_card h
  rw [hm, Fintype.card_fin (n := rankMax x - 1)] at ht
  rw [hmarks] at ht
  unfold stackCost
  rw [s.long_card h]
  exact ht

theorem exists_branch (h : Scales.D x * Scales.A x = T x) :
    ∃ b₀ : s.Branch hx l, s.ClassBound hx l d b₀ := by
  obtain ⟨b₀, -, hb⟩ := s.exists_common_branch hx l h
  exact ⟨b₀, hb d⟩

end Colmez.ChosenBottom.Stage
