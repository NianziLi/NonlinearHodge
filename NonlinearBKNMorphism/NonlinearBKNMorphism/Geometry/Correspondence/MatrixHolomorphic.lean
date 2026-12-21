import NonlinearBKNMorphism.Geometry.Correspondence.GroupRealForm
import NonlinearBKNMorphism.Geometry.Correspondence.CompactTangents

/-!
# Analytic continuation on a closed matrix subgroup

The polynomial equations in the ambient pair of matrices cut out the
group. Its exponential charts suffice to test holomorphicity. Equality
on a compact real form implies equality on the connected group.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism GroupAtlas Set

variable (G : ReductiveGroup)

local notation "E" => (Slot G.n → ℂ)

theorem polynomial_diff (P : MvPolynomial (Slot G.n) ℂ) :
    Differentiable ℂ (fun x : E => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

def ambientLaw : Law E where
  S := range G.coord
  e := G.coord 1
  M := G.ambientMul
  unit := mem_range_self _
  left := G.one_ambientMul
  right := G.ambientMul_one
  closed := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨a*b,(G.ambientMul_coord a b).symm⟩
  cut x hx := (G.mem_range_coord_iff x).mpr fun P hP =>
    hx _ (G.polynomial_diff P) (by rintro _ ⟨g,rfl⟩; exact hP g)

abbrev Lie := tangent (range G.coord) (G.coord 1)

/-- The point of the group in the translated exponential chart. -/
def param (g : G.Points) (v : G.Lie) : G.Points :=
  (show G.ambientLaw.chart (G.coord g) v ∈ range G.coord from
    G.ambientLaw.chart_mem (mem_range_self g) v).choose

theorem coord_param (g : G.Points) (v : G.Lie) :
    G.coord (G.param g v) = G.ambientLaw.chart (G.coord g) v :=
  (show G.ambientLaw.chart (G.coord g) v ∈ range G.coord from
    G.ambientLaw.chart_mem (mem_range_self g) v).choose_spec

theorem param_diff (g : G.Points) : Differentiable ℂ (G.coord ∘ G.param g) := by
  change Differentiable ℂ (fun v => G.coord (G.param g v))
  simp only [G.coord_param]
  exact (G.ambientMul (G.coord g)).differentiable.comp G.ambientLaw.exp_diff

theorem inverses (x : E) (hx : x ∈ G.ambientLaw.S) :
    ∃ y ∈ G.ambientLaw.S, G.ambientMul y x = G.coord 1 ∧
      ∀ z, G.ambientMul x (G.ambientMul y z) = z := by
  obtain ⟨g,rfl⟩ := hx
  refine ⟨G.coord g⁻¹,mem_range_self _,?_,fun z => ?_⟩
  · rw [G.ambientMul_coord,inv_mul_cancel]
  · rw [← G.ambientMul_assoc,G.ambientMul_coord,mul_inv_cancel,G.one_ambientMul]

/-- An arbitrary function on the group need only be tested along its
translated exponential maps. -/
theorem compact_unique (hc : IsPreconnected (range G.coord))
    (K : Subgroup G.Points) (hk : G.CompactRealForm (K : Set G.Points))
    {f : G.Points → ℂ} (hf : ∀ g, Differentiable ℂ (f ∘ G.param g))
    (hz : ∀ g ∈ K, f g = 0) (g : G.Points) : f g = 0 := by
  let A := G.coord '' (K : Set G.Points)
  let F := f ∘ Function.invFun G.coord
  have fe (a : G.Points) : F (G.coord a) = f a :=
    congrArg f (Function.leftInverse_invFun G.coord_injective a)
  have fd : ∀ x ∈ G.ambientLaw.S, Differentiable ℂ (F ∘ G.ambientLaw.chart x) := by
    rintro _ ⟨y,rfl⟩
    have eq : F ∘ G.ambientLaw.chart (G.coord y) = f ∘ G.param y := by
      funext v
      exact (congrArg F (G.coord_param y v).symm).trans (fe _)
    rw [eq]
    exact hf y
  have fs : G.ambientLaw.RealSpan A := fun _ hx _ hv => G.compact_tangent_span K hk hx hv
  have h₀ : ∀ a ∈ A, F a = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (fe _).trans (hz _ hx)
  exact (fe g).symm.trans (G.ambientLaw.identity G.inverses hc
    (image_subset_range _ _) ⟨1,K.one_mem,rfl⟩ fs fd h₀ _ (mem_range_self g))

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
