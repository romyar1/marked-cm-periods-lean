import ColmezArithmetic.SeesawPoleScale

/-!
# The two entries of a marked neighbor column

The cross term in the linear combination of the marked entries
cancels on the conjugate half because the distinguished unit has
norm minus one. On the chosen half the combination is multiplied
by the terminal generator.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw
variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ} {S : Finset (FinPlace E)}
    {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
local notation "p" => idem (S : Set (FinPlace E))
local notation "q" => star (idem (S : Set (FinPlace E)))
local notation "e" => terminalIdem S
local notation "η" => (normNegOne (E := E) : 𝔸f E)

include hπ

set_option maxHeartbeats 700000 in
theorem neighbour_link {x y t : 𝔸f E} (ht : p*t = p*(x+η*y)) :
    e * (x + axisScale S π * t) + η * (e * (y + axisScale S π * t * star (η*p))) =
      (q + p*π.val)*(x+η*y) := by
  obtain ⟨hp,hq,hpq,he⟩ := scale_parts hπ
  have hη : η * star η = -1 := by rw [mul_comm,star_normNegOne_mul_self]
  rw [he,star_mul']
  unfold axisScale
  grind

set_option maxHeartbeats 650000 in
theorem neighbour_rows {x y t : 𝔸f E} (hx : x ∈ Ô E) (hy : y ∈ Ô E)
    (ht : p*t = p*(x+η*y)) (hti : t ∈ Ô E)
    {u v : 𝔸f E} (hu : e*u = e*(x + axisScale S π * t))
    (hv : e*v = e*(y + axisScale S π * t * star (η*p))) :
    e*u + η*(e*v) ∈ Ô E ∧ (1-q)*(e*v) ∈ Ô E ∧ p*(N * star (e*v)) ∈ Ô E ∧
      ∃ d ∈ Ô E, p*(u + η*v) = N*d := by
  obtain ⟨hp,hq,hpq,he⟩ := scale_parts hπ
  obtain ⟨hπi,hdiv⟩ := scale_integral hπ
  have hη : η ∈ Ô E := normNegOne.val.prop
  have hj : p ∈ Ô E := idem_mem_Ô _
  have hk : q ∈ Ô E := star_mem_Ô hj
  have hxy := add_mem hx (mul_mem hη hy)
  have hl : e*u + η*(e*v) = (q + p*π.val)*(x+η*y) := by
    rw [hu,hv,neighbour_link hπ ht]
  refine ⟨hl.symm ▸ mul_mem (add_mem hk (mul_mem hj hπi)) hxy,?_,?_,?_⟩
  · have heq : (1-q)*(e*v) = p*y := by
      rw [hv,star_mul',he]
      grind
    rw [heq]
    exact mul_mem hj hy
  · have hvN : (N : 𝔸f E) * (e*v) ∈ Ô E := by
      rw [hv,mul_left_comm,mul_add,← mul_assoc (N : 𝔸f E),← mul_assoc (N : 𝔸f E)]
      exact mul_mem (idem_mem_Ô _) (add_mem (mul_mem (natCast_mem _ _) hy)
        (mul_mem (mul_mem (scale_multiple hπ) hti) (star_mem_Ô (mul_mem hη hj))))
    exact mul_mem hj (by simpa only [star_mul',star_natCast] using star_mem_Ô hvN)
  · refine ⟨p * star π⁻¹.val * (x+η*y),mul_mem hdiv hxy,?_⟩
    have heq : p*(u + η*v) = p*(e*u + η*(e*v)) := by grind
    rw [heq,hl,← mul_assoc (N : 𝔸f E),mul_left_comm (N : 𝔸f E) p,scale_product hπ]
    grind

end Colmez.Seesaw
