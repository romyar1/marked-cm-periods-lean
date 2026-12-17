import ColmezArithmetic.TerminalMirabolic
import ColmezArithmetic.TerminalRepresentation
import ColmezArithmetic.RankReindexGroup

/-!
# The marked row in arbitrary adelic coordinates

The local test for mirabolic membership adapts lines 304–319
of Axiom Math, New/UpperBound/Divisibility/SetupAtLevel.lean,
revision c578e9b1, Apache 2.0.
-/
noncomputable section
open Matrix Finset Valued WithZero New New.IsSplitLevel New.Gf New.Space
open Colmez.RankChain.Relabel
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {P S : Finset (FinPlace E)} {N : ℕ}
    [Fact N.Prime] [hP : IsSplitLevel P N] [hS : IsSplitLevel S N]
    (i : n ⊕ Unit ≃ R)

def MarkedRow (S : Finset (FinPlace E)) (d : R) (k : Gf E R) : Prop :=
  ∀ w ∈ S, ∀ b, v (((k.atPlace w).val - 1) d b) ≤ exp (-1)

theorem row_relabel {k : Gf E R} :
    MarkedRow S (.inr ()) (finitePart i.symm k) ↔ MarkedRow S (i (.inr ())) k := by
  have h (w : FinPlace E) (b : n ⊕ Unit) :
      (((finitePart i.symm k).atPlace w).val - 1) (.inr ()) b =
        ((k.atPlace w).val - 1) (i (.inr ())) (i b) := by
    change k.atPlace w (i (.inr ())) (i b) - (1 : Matrix (n ⊕ Unit) _ (LocField w)) (.inr ()) b =
      k.atPlace w (i (.inr ())) (i b) - (1 : Matrix R R (LocField w)) (i (.inr ())) (i b)
    by_cases hb : (Sum.inr () : n ⊕ Unit) = b
    · subst b
      simp
    · simp [hb]
  simp only [MarkedRow,h]
  constructor
  · intro h w hw b
    simpa using h w hw (i.symm b)
  · exact fun h w hw b => h w hw (i b)

def basis (S : Finset (FinPlace E)) : Gf E R :=
  hP.terminalEmbed (reindexGL i (hP.diagN n S))

def project (g : Gf E R) (k : Gf E R) : GL (n ⊕ Unit) (LocProd P) :=
  (reindexGL i).symm (atPlaces P (g⁻¹ * k * g))

omit hS in
theorem project_basis (k : Gf E R) :
    project (P := P) i (basis (P := P) i S) k =
      atPlaces P ((shift (P := P) n S)⁻¹ * finitePart i.symm k * shift (P := P) n S) := by
  have he : (reindexGL i).symm (atPlaces P k) = atPlaces P (finitePart i.symm k) :=
    Units.ext (Matrix.ext fun _ _ => rfl)
  simp [project,basis,shift,he]

omit [Fact N.Prime] in
theorem project_localPoint (g : Gf E R) (a : GL (n ⊕ Unit) (LocProd P)) :
    project i g (localPoint i g a) = a := by
  change (reindexGL i).symm (atPlaces P (g⁻¹ * (g * hP.terminalEmbed (reindexGL i a) * g⁻¹) * g)) = a
  simp [mul_assoc]

theorem supported_relabel {k : Gf E R} (hk : k ∈ supportedOn R P) :
    finitePart i.symm k ∈ supportedOn (n ⊕ Unit) P := by
  refine mem_supportedOn.mpr fun w hw hw' => Units.ext (Matrix.ext fun a b => ?_)
  change k.atPlace w (i a) (i b) = _
  rw [mem_supportedOn.mp hk w hw hw']
  by_cases h : a = b <;> simp [h]

omit hS in
theorem localPoint_supported (a : GL (n ⊕ Unit) (LocProd P)) :
    localPoint i (basis (P := P) i S) a ∈ supportedOn R P :=
  mul_mem (mul_mem (terminalEmbed_mem_supportedOn _) (terminalEmbed_mem_supportedOn _))
    (inv_mem (terminalEmbed_mem_supportedOn _))

include hS in
theorem project_mem {K : Subgroup (Gf E R)}
    (hk : ∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k) (k : K) :
    project (P := P) i (basis (P := P) i S) k.val ∈ mirabolic := by
  have h_ne (k' : K) : directDatum
      (project (P := P) i (basis (P := P) i S) k'.val).val ≠ 0 := by
    obtain ⟨hs, hr⟩ := hk _ k'.prop
    have hi := (row_relabel i).mpr (hk _ k'⁻¹.prop).2
    rw [Subgroup.coe_inv, map_inv] at hi
    rw [project_basis]
    exact (directDatum_conj_ne_zero_iff _).2 fun w _ =>
      ⟨(mem_stdLevel_iff.1 (integral i.symm hs) w).isIntMatrix, hi (star w),
        (row_relabel i).mpr hr w⟩
  have h_inv : directDatum
      (project (P := P) i (basis (P := P) i S) k.val)⁻¹.val ≠ 0 := by
    simpa [project,mul_assoc] using h_ne k⁻¹
  obtain ⟨a, hcol, ha⟩ := exists_inclGL_eq (h_ne k) h_inv
  have hl : (reductionGL a).valᵀ (.inr ()) = lastBasisVector := (ite_ne_right_iff.1 hcol).1
  exact ⟨a, (mulVec_single_one ..).trans hl, ha⟩

include hS in
theorem localPoint_marked {a : GL (n ⊕ Unit) (LocProd P)} (ha : a ∈ mirabolic) :
    localPoint i (basis (P := P) i S) a ∈ stdLevel E R ∧
      MarkedRow S (i (.inr ())) (localPoint i (basis (P := P) i S) a) := by
  have he := project_localPoint i (basis (P := P) i S) a
  rw [project_basis] at he
  obtain ⟨hg,hr⟩ := standard_and_row_of_mirabolic
    (supported_relabel i (localPoint_supported (S := S) i a)) (he.symm ▸ ha)
  refine ⟨?_,(row_relabel i).mp hr⟩
  have hi := integral i hg
  have h (k : Gf E R) : finitePart i (finitePart i.symm k) = k := by
    refine Gf.ext fun w => Units.ext (Matrix.ext fun a b => ?_)
    change k.atPlace w (i (i.symm a)) (i (i.symm b)) = _
    simp
  rwa [h] at hi

end Colmez.Terminal
