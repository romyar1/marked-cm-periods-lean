import ColmezArithmetic.ChosenBottom
import ColmezArithmetic.SeparationNorm
import ColmezArithmetic.SeparationCollision
import ColmezArithmetic.SeparationWeil

/-!
# The actual cyclotomic towers above a marked type

The fixed field remembers its induced type. The variable field has a
marked place, a norm-one choice for 1 + ζ, and precisely A long marks
for all sufficiently large scales. The choices of the three large
primes are kept separate from existence of the cyclotomic stages.
-/
noncomputable section
open New NumberField SharedLean.CM Filter IsCyclotomicExtension
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} (a : ChosenBottom S η)

def Q : ℕ := by
  let := a.t
  exact a.refined.Q

theorem Q_pos : 0 < a.Q := by
  let := a.t
  exact a.refined.Q_pos

def imaginary : 𝓞 a.F := by
  let := a.t
  exact a.data.r

structure Stage (x : ℕ) where
  L : Type
  [fieldL : Field L]
  [typeL : CMType L]
  [alg : Algebra a.F L]
  [cycl : IsCyclotomicExtension {q a.Q x} a.F L]
  induced : TypeExtends (algebraMap a.F L)
  w : InfinitePlace L
  restriction : (Φ w).comp (algebraMap a.F L) = Φ a.v
  ζ : L
  prim : IsPrimitiveRoot ζ (q a.Q x)
  norm : Algebra.norm a.F (1 + ζ) = 1

attribute [instance] Stage.fieldL Stage.typeL Stage.alg Stage.cycl

theorem stage_exists (x : ℕ) : Nonempty (a.Stage x) := by
  let := a.t
  let L := CyclotomicField (q a.Q x) a.F
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  have : IsCMField L := cm_of_cyclotomic a.F (n := q a.Q x)
  obtain ⟨t, ht⟩ := exists_induced_type a.F L (algebraMap a.F L)
  obtain ⟨w, hw⟩ := ht.lift_mark a.v
  have : IsCyclotomicExtension {q a.refined.Q x} a.F L :=
    inferInstanceAs (IsCyclotomicExtension {q a.Q x} a.F L)
  obtain ⟨ζ, hz, hn⟩ := a.refined.exists_norm_one_root (E := L) x
  exact ⟨⟨L, ht, w, hw, ζ, hz, hn⟩⟩

namespace Stage
variable {a} {x : ℕ} (s : Stage a x)

def field : Overfield η := by
  let := a.t
  exact { L := s.L
          incl := ((algebraMap a.F s.L).comp a.data.embedding).toRatAlgHom
          lift := (Φ s.w).toRatAlgHom
          restriction := AlgHom.ext fun y =>
            (RingHom.congr_fun s.restriction (a.data.embedding y)).trans
              (RingHom.congr_fun a.restriction y) }

theorem represents : Represents (s.field.induce S) s.typeL := by
  let := a.t
  intro v
  obtain ⟨w, hw⟩ := (s.induced.comp a.data.induced) v
  change ((@New.Φ s.L _ s.typeL.toPlaceEmbedding v).comp
    ((algebraMap a.F s.L).comp a.data.embedding)).toRatAlgHom ∈ S.val
  rw [hw]
  exact a.matchType w

theorem marks (hc : D x * A x = T x) :
    Nat.card (MarkPlaces a.F s.w (s.ζ ^ A x)) = A x ∧
    T x ≤ Fintype.card (InfinitePlace s.L) ∧
    Fintype.card (InfinitePlace s.L) ≤ Fintype.card (InfinitePlace a.F) * a.Q * D x * A x := by
  let := a.t
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  exact a.refined.mark_bounds s.induced s.w s.prim (adjoin_primitive_root_eq_top s.prim) hc

/-- The finite idele, polarization equation and splitting character are
available on this stage with the chosen CM type. -/
theorem weil : Nonempty (MarkedWeil (algebraMap (𝓞 a.F) (𝓞 s.L) a.imaginary)
    ((discr a.F).natAbs * q a.Q x)) := by
  let := a.t
  have : IsCyclotomicExtension {q a.refined.Q x} a.F s.L := s.cycl
  exact a.refined.marked_weil x s.induced

end Stage

theorem stages_with_levels (hw : SplitWindow (galoisClosureC a.F)) :
    ∀ᶠ x : ℕ in atTop, ∃ s : a.Stage x,
      Nat.card (MarkPlaces a.F s.w (s.ζ ^ A x)) = A x ∧
      Nonempty (SplitLevels a.F s.L (discr a.F).natAbs a.Q x) := by
  let := a.t
  filter_upwards [marks_count, levels_of_splitWindow hw (Int.natAbs_pos.mpr (discr_ne_zero a.F))
    a.Q_pos a.refined.two_dvd a.refined.three_dvd] with x hc hl
  obtain ⟨s⟩ := a.stage_exists x
  exact ⟨s, (s.marks hc).1, hl s.L⟩

end Colmez.ChosenBottom
