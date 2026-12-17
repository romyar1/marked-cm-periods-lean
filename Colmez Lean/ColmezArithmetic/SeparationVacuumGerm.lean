import ColmezArithmetic.SeparationVacuumConjugate
import ColmezArithmetic.SeparationVacuumTaylor
import ColmezArithmetic.SeparationVacuumTorsion

/-!
# The rank-one input in rational torsion coordinates

Only an ordinary one-variable Taylor identity on rationally translated
primitive theta sections is used. The displacement in the second
chart need only be specified modulo four times the denominator.
-/

noncomputable section
open New New.Space New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum

variable {E : Type} [Field E] [CMType E] [W : WeilData E]

def shiftedSeries (u : Unit → E) (c : ℂ) (s : InfinitePlace E → ℂ)
    (v : InfinitePlace E × Unit → ℂ) : PowerSeries ℂ :=
  taylorAtZero fun t : ℂ => ratShift (-u) (entireTheta (c • (stdSpace E Unit).vacElem))
    (fun p => s p.1 * (t * v p))

theorem shiftedSeries_eq {u : Unit → E} {x : Unit → 𝔸f E} {N : ℕ}
    (hx : N • x ∈ stdLattice E Unit) (hu : Approximates x N u) (c : ℂ)
    (s : InfinitePlace E → ℂ) (v : InfinitePlace E × Unit → ℂ) :
    shiftedSeries u c s v =
      line v ((stdSpace E Unit).jetSeriesPi s
        ((stdSpace E Unit).ϱ (finVec x) (c • (stdSpace E Unit).vacElem))) := by
  let V := stdSpace E Unit
  have h := rho_finVec_mem_finitePart x (V.finitePart.smul_mem c V.vacElem_mem_finitePart)
  rw [line_jet h, entire_approx V hx hu]
  rfl

theorem Approximates.torsion {n : Type} [Fintype n] {u : n → E} {x : n → 𝔸f E} {N : ℕ}
    (hu : Approximates x N u) (hx : N • x ∈ stdLattice E n) :
    N • u ∈ idealLattice E n := by
  obtain ⟨y,hy,he⟩ := hu
  rw [mem_idealLattice, map_nsmul, he, smul_add]
  exact add_mem hx (nsmul_mem (nsmul_mem hy _) _)

theorem conjugate_of_lines {I J : Type} [Fintype I] [Fintype J] (σ : ℂ ≃+* ℂ)
    (e : J → I) {F : MvPowerSeries I ℂ} {G : MvPowerSeries J ℂ}
    (h : ∀ v : I → ℂ, (line v F).map (σ : ℂ →+* ℂ) = line ((σ ∘ v) ∘ e) G) :
    F.map (σ : ℂ →+* ℂ) = G.rename e := by
  refine lines_determine fun w => ?_
  let v := σ.symm ∘ w
  have he : (σ : ℂ →+* ℂ) ∘ v = w := funext fun i => σ.apply_symm_apply (w i)
  rw [← he, line_map, line_rename]
  exact h v

namespace Tate
variable {σ : ℂ ≃+* ℂ} (T : Tate E σ) (h : UnitCertificate E)
    {s t : InfinitePlace E → ℂ} {c₀ c : ℂ}

/-- Corresponding rational torsion points are compared by their
finite coordinates in the two frames, with generators α and uσ α.
Only one compatible target lift is needed for each source point. -/
def RationalGerms (s t : InfinitePlace E → ℂ) (c₀ c : ℂ) : Prop :=
  let _ := T.weil h
  ∀ N : ℕ, N ≠ 0 → ∀ u : Unit → E, N • u ∈ idealLattice E Unit →
    ∃ u' : Unit → Fibre E σ, Approximates (E := Fibre E σ) (finiteImage (E := E) u) N u' ∧
      ∀ v : InfinitePlace E × Unit → ℂ,
        (shiftedSeries u c₀ s v).map (σ : ℂ →+* ℂ) =
          shiftedSeries u' c (t ∘ (places E σ).symm) ((σ ∘ v) ∘ Prod.map (places E σ).symm id)

theorem germ_of_rational (H : T.RationalGerms h s t c₀ c) : T.Germ h s t c₀ c := by
  let W' := T.weil h
  intro z
  let x : Unit → 𝔸f E := fun _ => z
  obtain ⟨N,hN,hx⟩ := denominator x
  obtain ⟨u,hu⟩ := rational_approx x hN
  obtain ⟨u',hu',hser⟩ := H N hN u (hu.torsion hx)
  have ha : Approximates (E := Fibre E σ) x N u' := by
    obtain ⟨y,hy,he⟩ := hu
    obtain ⟨w,hw,he'⟩ := hu'
    let w₀ : Unit → 𝔸f E := w
    refine ⟨y + w₀, add_mem hy hw, ?_⟩
    refine he'.trans ?_
    change finiteImage u + (4 * N) • w₀ = x + (4 * N) • (y + w₀)
    rw [he, add_assoc, smul_add]
  refine conjugate_of_lines σ _ fun v => ?_
  have hq := hser v
  rw [shiftedSeries_eq hx hu, shiftedSeries_eq (E := Fibre E σ) hx ha] at hq
  exact hq

end Tate
end Colmez.Vacuum
