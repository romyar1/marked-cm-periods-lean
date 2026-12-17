import ColmezArithmetic.RankRowIndex
import ColmezArithmetic.RankFillingData
import ColmezArithmetic.RankFillingComap
import New.Spanning.Unfolding.ReducedGroups
import Lib.SiegelWeil.Mass

/-!
# Source classes of the marked filling

First count the possible rows at the terminal prime, then use
the reduction homomorphism on the stabilizer to account for the
two auxiliary primes. Freeness changes the mass to a class count.
The tower calculation follows Axiom Math,
`New/Spanning/Unfolding/FillingAdmissible.lean`, lines 1018–1038,
revision c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.
-/
noncomputable section
open New New.Space New.Filling NumberField SharedLean.CM Subgroup
open scoped Classical
namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem class_count (hK : S.sourceLevel = S.principalLevel.comap S.inclHFin)
    (hI : (S.latticeStabilizer.comap S.inclHFin).relIndex (stdLevel E 𝔰.κ) =
      (S.N ^ 𝔰.k - 1 : ℕ) ^ Fintype.card (InfinitePlace E)) :
    (Fintype.card S.Classes : ℝ) = Nat.card (S.reducedImage besselH) *
      (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E * mass E 𝔰.k := by
  have hcard : (Fintype.card S.Classes : ℝ) =
      S.sourceLevel.relIndex (stdLevel E 𝔰.κ) * mass E 𝔰.k := by
    unfold Shape.k
    erw [Fintype.card_eq_nat_card, card_classes_eq_classSum S.classAut_eq_bot,
      classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass]
  have hidx : S.sourceLevel.relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by
    rw [hK, S.relIndex_comap_principalLevel]
  rw [hcard, ← relIndex_mul_relIndex _ _ _ (hK.trans_le (comap_mono (map_subtype_le _)))
    (fun x hx ↦ (S.inclHFin_mem_latticeStabilizer_iff.1 hx).1), hidx, hI, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow _ _ S.N_prime.pos), Nat.cast_one, Nat.cast_pow]

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L]
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

local notation "D₀" => s.fillingData hx l hc h B

theorem fillingData_source : (D₀).sourceLevel = (D₀).principalLevel.comap (D₀).inclHFin :=
  (RankFilling.comap_eq D₀
    (s.filling_ideal hx l hc D₀ rfl (s.fillingData_mem hx l hc h B))
    (s.characters hx l hc).ideal).symm

theorem fillingData_index :
    ((D₀).latticeStabilizer.comap (D₀).inclHFin).relIndex (stdLevel s.L (s.initialShape hx).κ) =
      (l.N ^ (s.initialShape hx).k - 1 : ℕ) ^ s.f :=
  row_index D₀ l.terminal.stageSplit (s.branch hx l hc).norm rfl

theorem fillingData_classes :
    (Fintype.card (D₀).Classes : ℝ) = Nat.card ((D₀).reducedImage besselH) *
      (l.N ^ (s.initialShape hx).k - 1) ^ s.f * mass s.L (s.initialShape hx).k :=
  class_count D₀ (s.fillingData_source hx l hc h B) (s.fillingData_index hx l hc h B)

end Colmez.ChosenBottom.Stage
