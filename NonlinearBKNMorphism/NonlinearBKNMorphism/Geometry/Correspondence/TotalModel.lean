import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.HodgeVariation.SliceNN
import NonlinearBKNMorphism.Geometry.HodgeVariation.NijenhuisChart

/-!
# The complex model of a smooth almost complex manifold

The model of the original charts is merely real. Embed its tangent
space by the graph of the complex structure and use complex projection
to get a single model of the required dimension.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

set_option maxHeartbeats 800000

variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]

theorem real_model (T : D →ₗ[ℝ] D) (h : ∀ v, T (T v) = -v) :
    Nonempty (D ≃L[ℝ] Model D) := by
  let A := (Module.finBasis ℝ D).equivFun
  let L : D →ₗ[ℝ] (Fin (Module.finrank ℝ D) → ℂ) :=
    { toFun := fun x i => ⟨A x i,-A (T x) i⟩
      map_add' := by
        intro x y
        funext i
        apply Complex.ext <;> simp [add_comm]
      map_smul' := by
        intro r x
        funext i
        apply Complex.ext <;> simp }
  have inj : Function.Injective L.toContinuousLinearMap := by
    intro x y e
    exact A.injective (funext fun i => congrArg Complex.re (congrFun e i))
  have stable (x : D) : Complex.I • L.toContinuousLinearMap x ∈
      LinearMap.range L.toContinuousLinearMap.toLinearMap := by
    refine ⟨T x,?_⟩
    change L (T x) = Complex.I • L x
    funext i
    apply Complex.ext <;> simp [L,h]
  obtain ⟨p,hp⟩ := projection L.toContinuousLinearMap inj stable
  let U := (p.restrictScalars ℝ).toLinearMap.comp L
  exact ⟨(LinearEquiv.ofBijective U hp).toContinuousLinearEquiv⟩

/-- Expression of the total endomorphism in a fixed real chart. -/
def inCoordinates (J : X → D →ₗ[ℝ] D) (p : X) (z : D) : D →L[ℝ] D :=
  let c := chartAt D p
  (realD D D c (c.symm z)).comp
    ((J (c.symm z)).toContinuousLinearMap.comp (realD D D c.symm z))

variable {J : X → D →ₗ[ℝ] D}

theorem inCoordinates_apply (J : X → D →ₗ[ℝ] D) (p : X) {x : X}
    (hx : x ∈ (chartAt D p).source) (v : D) :
    inCoordinates J p (chartAt D p x) (realD D D (chartAt D p) x v) =
      realD D D (chartAt D p) x (J x v) := by
  have h := realD_left_inv (D := D) (A := D) (chartAt D p) hx
    ((mdifferentiable_chart (I := 𝓘(ℝ,D)) p).mdifferentiableAt hx)
    ((contMDiffOn_chart_symm.contMDiffAt
      ((chartAt D p).open_target.mem_nhds ((chartAt D p).map_source hx))).mdifferentiableAt
      (n := ∞) (by simp)) v
  simp only [inCoordinates,ContinuousLinearMap.comp_apply,
    h,(chartAt D p).left_inv hx]
  rfl

theorem inCoordinates_square (hs : ∀ x v, J x (J x v) = -v) (p : X)
    (z : D) (hz : z ∈ (chartAt D p).target) (v : D) :
    inCoordinates J p z (inCoordinates J p z v) = -v := by
  let c := chartAt D p
  have h := realD_left_inv (D := D) (A := D) c.symm hz
    ((contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt
      (n := ∞) (by simp))
    ((mdifferentiable_chart (I := 𝓘(ℝ,D)) p).mdifferentiableAt (c.map_target hz)) v
  have e := inCoordinates_apply J p (c.map_target hz) (J (c.symm z) (realD D D c.symm z v))
  change inCoordinates J p (c (c.symm z)) _ = _ at e
  rw [c.right_inv hz,hs,map_neg] at e
  exact e.trans (congrArg Neg.neg h)

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
