import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialKernel
import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalDimension

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace DifferentialPeriod
open CurveTensor

theorem gradient_constant [CompactSpace X] [ConnectedSpace X] (h : ComplexAtlas X)
    (f : ↥(forms X 0 0)) (he : delta h 1 (gradient h f) = 0) (x y : X) :
    f.val x = f.val y := by
  have hi : delta h 1 (gradient h (Complex.I • f)) = 0 := by rw [map_smul,map_smul,he,smul_zero]
  apply Complex.ext
  · exact constant_real _ (gradient_harmonic h f he) x y
  · have eu := constant_real _ (gradient_harmonic h _ hi) x y
    change (Complex.I * f.val x).re = (Complex.I * f.val y).re at eu
    simpa using eu

theorem gradient_zero [CompactSpace X] [ConnectedSpace X] (h : ComplexAtlas X)
    (f : ↥(forms X 0 0)) (he : delta h 1 (gradient h f) = 0) :
    gradient h f = 0 := by
  apply Subtype.ext
  funext x
  have eq : f.val ∘ (chartAt ℂ x).symm = fun _ => f.val x :=
    funext fun _ => gradient_constant h f he _ _
  have hz := gradient_at h f x x (mem_chart_source ℂ x)
  rw [coeff_center,eq] at hz
  rw [← hz]
  unfold dz
  rw [show star ∘ (fun _ : ℂ => f.val x) = (fun _ => star (f.val x)) from rfl,
    dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
  exact star_zero _

abbrev FunctionCohomology (h : ComplexAtlas X) :=
  ↥(forms X 0 1) ⧸ LinearMap.range (delta h 0)

def cohomologyMap (h : ComplexAtlas X) :
    ↥(LinearMap.ker (delta h 1)) →ₗ⋆[ℂ] FunctionCohomology h where
  toFun a := (delta h 0).range.mkQ (conjugate h 1 0 a.val)
  map_add' a b := by simp only [Submodule.coe_add,map_add]
  map_smul' c a := by simp only [Submodule.coe_smul_of_tower,map_smulₛₗ,RingHom.id_apply]

theorem conjugate_twice (h : ComplexAtlas X) (p q : ℤ) (f : ↥(forms X p q)) :
    conjugate h q p (conjugate h p q f) = f :=
  Subtype.ext (funext fun x => star_star (f.val x))

theorem cohomology_injective [CompactSpace X] [ConnectedSpace X] (h : ComplexAtlas X) :
    Function.Injective (cohomologyMap h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have hf : conjugate h 1 0 a.val ∈ LinearMap.range (delta h 0) := by
    rw [← Submodule.ker_mkQ (delta h 0).range,LinearMap.mem_ker]
    exact ha
  obtain ⟨f,hf⟩ := hf
  have eg : gradient h (conjugate h 0 0 f) = a.val := by
    change conjugate h 0 1 (delta h 0 (conjugate h 0 0 (conjugate h 0 0 f))) = a.val
    rw [conjugate_twice,hf,conjugate_twice]
  apply Subtype.ext
  rw [← eg]
  exact gradient_zero h _ (by rw [eg]; exact a.property)

/-- A Dolbeault class has an antiholomorphic representative, obtained
by subtracting the conjugate of a holomorphic-direction gradient. -/
theorem cohomology_surjective [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) :
    Function.Surjective (cohomologyMap h) := by
  intro b
  obtain ⟨v,rfl⟩ := (delta h 0).range.mkQ_surjective b
  obtain ⟨f,hf⟩ := canonical_exact h (conjugate h 0 1 v)
  have he : conjugate h 0 1 v - gradient h f ∈ LinearMap.ker (delta h 1) := by
    rw [LinearMap.mem_ker,map_sub,hf,sub_self]
  refine ⟨⟨_,he⟩,?_⟩
  change (delta h 0).range.mkQ (conjugate h 1 0 (conjugate h 0 1 v - gradient h f)) = _
  have hg : conjugate h 1 0 (gradient h f) = delta h 0 (conjugate h 0 0 f) :=
    conjugate_twice h 0 1 _
  have hz : (delta h 0).range.mkQ (delta h 0 (conjugate h 0 0 f)) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨_,rfl⟩
  rw [map_sub,conjugate_twice,hg,map_sub,hz,sub_zero]

/-- Conjugation induces a canonical antilinear equivalence
from holomorphic one-forms onto the Dolbeault cohomology of functions. -/
def cohomologyEquiv [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : ComplexAtlas X) :
    ↥(LinearMap.ker (delta h 1)) ≃ₗ⋆[ℂ] FunctionCohomology h :=
  LinearEquiv.ofBijective (cohomologyMap h)
    ⟨cohomology_injective h,cohomology_surjective h⟩

theorem coker_zero_rank [T2Space X] [CompactSpace X] {g : ℕ} (h : ComplexAtlas X)
    (hg : HasGenus X g) :
    FiniteDimensional ℂ (FunctionCohomology h) ∧
      Module.finrank ℂ (FunctionCohomology h) = g := by
  let : ConnectedSpace X := hg.1
  obtain ⟨hf,hr⟩ := kernel_one_rank h hg
  let e := cohomologyEquiv h
  have he := rank_eq_of_equiv_equiv (star : ℂ → ℂ) e.toAddEquiv
    (Function.Involutive.bijective star_star) (fun r m => e.map_smulₛₗ r m)
  refine ⟨Module.Finite.of_surjective (cohomologyMap h) e.surjective,?_⟩
  rw [← hr]
  exact congrArg Cardinal.toNat he.symm

end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
