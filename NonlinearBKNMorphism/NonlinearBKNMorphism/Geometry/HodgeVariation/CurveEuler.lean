import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskQuotient
import NonlinearBKNMorphism.Geometry.HodgeVariation.PencilSequence
import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialKernel

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open DifferentialPeriod MarkedOrbit Module
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable [T2Space X] [CompactSpace X]

omit [T2Space X] in
theorem ker_scalar [ConnectedSpace X] (h : ComplexAtlas X) :
    FiniteDimensional ℂ ↥(delta h 0).ker ∧ finrank ℂ ↥(delta h 0).ker = 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let ev : ↥(delta h 0).ker →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq (f : ↥(delta h 0).ker) (y : X) : f.val.val y = ev f := by
    apply scalar_rigid
    intro i
    apply (analytic_of_delta_zero h 0 f.val f.property i i (mem_chart_source ℂ i)).congr
    exact Eventually.of_forall (fun z => by simp [coeff])
  have hv : Function.Bijective ev := by
    constructor
    · intro f g he
      apply Subtype.ext
      apply Subtype.ext
      funext y
      rw [eq f y,he,eq g y]
    · intro c
      let f := fun _ : X => c
      have he (i : X) : coeff 0 0 f i = fun _ => c := by funext; simp [coeff,f]
      have hf : f ∈ forms X 0 0 := by
        intro i y hy
        rw [he]
        exact contDiffAt_const
      refine ⟨⟨⟨f,hf⟩,?_⟩,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      funext y
      change dbar (coeff 0 0 f y) (chartAt ℂ y y) 1 = 0
      rw [he,dbar_eq_zero_of_differentiableAt (differentiableAt_const c)]
      rfl
  exact ⟨FiniteDimensional.of_injective ev hv.injective,
    (LinearEquiv.ofBijective ev hv).finrank_eq.trans (finrank_self ℂ)⟩

omit [T2Space X] in
theorem ker_tangent [ConnectedSpace X] (h : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X) :
    FiniteDimensional ℂ ↥(delta h (-1)).ker ∧ finrank ℂ ↥(delta h (-1)).ker = 0 := by
  have he : (delta h (-1)).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    let v := fun i x => (change i x)⁻¹ * f.val x
    have hv : HolomorphicField v := by
      constructor
      · intro i x hi
        apply (analytic_of_delta_zero h (-1) f hf i x hi).congr
        exact Eventually.of_forall (fun _ => by simp [coeff,v])
      · intro i j x hi hj
        have he : change j x * deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) =
            change i x :=
          jac_chain hi hj (h i j x hi hj) (h j x x hj (mem_chart_source ℂ x))
        dsimp only [v]
        have hi' := change_ne h hi
        have hj' := change_ne h hj
        field_simp
        linear_combination f.val x * he
    apply Subtype.ext
    funext x
    have he := field_zero hg hv x x (mem_chart_source ℂ x)
    simpa [v] using he
  rw [he]
  exact ⟨inferInstance,finrank_bot ℂ _⟩

theorem exists_pencil [ConnectedSpace X] (h : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X) :
    Nonempty (Pencil h) := by
  obtain ⟨a,b,ha,_,hi⟩ := hg
  obtain ⟨x,hx⟩ := hi 1 0 (Or.inl one_ne_zero)
  have hx' : a x x ≠ 0 := by simpa using hx
  obtain ⟨w,hw,he⟩ := (ker_delta_one h (fun x => a x x)).mp ⟨a,ha,fun _ => rfl⟩
  apply pencil_of_finite_zeros h w hw
  rw [he]
  exact (differentialFiniteZeros ha ⟨x,hx'⟩).1

variable {ι : Type} [Fintype ι]

/-- The two filtrations of the extension of the trivial line by itself
give the Euler characteristic identity. All kernel dimensions are
calculated on the original compact curve. -/
theorem disk_euler (D : CurveDisks X ι) {g : ℕ} (h : ComplexAtlas X)
    (hg : HasGenus X g) (h2 : 2 ≤ g)
    [FiniteDimensional ℂ (Coker (delta h 0))]
    [FiniteDimensional ℂ (Coker (delta h 1))] :
    finrank ℂ D.tangentAtlas.H1 + finrank ℂ (Coker (delta h 1)) + 2 =
      g + 2 * finrank ℂ (Coker (delta h 0)) := by
  let _ : ConnectedSpace X := hg.1
  have ht := geometricGenusOfSurfaceGenus h hg h2
  obtain ⟨P⟩ := exists_pencil h ht
  obtain ⟨ht0,ht1⟩ := ker_tangent h ht
  obtain ⟨hs0,hs1⟩ := ker_scalar h
  obtain ⟨hk0,hk1⟩ := kernel_one_rank h hg
  have hd := D.finite_tangent_cohomology
  have hf : FiniteDimensional ℂ (Coker (delta h (-1))) :=
    FiniteDimensional.of_injective (diskEquiv D h).toLinearMap (diskEquiv D h).injective
  have he := P.euler_rel
  rw [hs1,ht1,hk1,(diskEquiv D h).finrank_eq] at he
  omega

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
