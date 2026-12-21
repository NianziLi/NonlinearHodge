import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedImmersion
import NonlinearBKNMorphism.Geometry.HiggsBundles.AssociatedHiggsProductFrames

/-!
# Holomorphic associated quotients and principal Higgs coefficients

Apply the gluing theorem for principal product frames to the charts
on the associated orbit quotient. The gluing theorem uses the positive
orbit map. Thus the parameter is the negative of the principal
coefficient in the inverse-action convention.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    {D : Principal S G P E} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

open NonlinearHodge.PaperGeometry.AssociatedHiggs
local instance tangentBracket (K : ComplexManifold.{u}) [Group K.carrier] :
    Bracket K.model K.model := groupTangentBracket K

private theorem analytic_of_smooth {M N X Y : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [FiniteDimensional ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [TopologicalSpace X] [ChartedSpace M X] [TopologicalSpace Y] [ChartedSpace N Y]
    {g : X → Y} {x : X} (h : ContMDiffAt 𝓘(ℂ,M) 𝓘(ℂ,N) ∞ g x) :
    ContMDiffAt 𝓘(ℂ,M) 𝓘(ℂ,N) ⊤ g x := by
  let _ := FiniteDimensional.completeSpace ℂ N
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp h
  let F := chartAt N (g x) ∘ g ∘ (chartAt M x).symm
  let z := chartAt M x x
  change ContDiffWithinAt ℂ ∞ F (range (id : M → M)) z at hd
  rw [range_id,contDiffWithinAt_univ] at hd
  have hh : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ 1 F w := (hd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp hh
  have du : DifferentiableOn ℂ F U := fun _ hw =>
    ((hU hw).differentiableAt one_ne_zero).differentiableWithinAt
  exact contMDiffAt_iff.mpr ⟨hc,
    (MultiComplexRegularity.differentiableOn_analyticOnNhd ho du z hz).contDiffAt.contDiffWithinAt⟩

namespace Atlas

variable (C : Atlas D Y)

include D in
/-- The complex structure group, including analytic multiplication. -/
theorem analyticLie : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier := by
  let _ := ClassicalBundles.Principal.principalLieGroup D
  let _ : ChartedSpace (G.model × G.model) (G.carrier × G.carrier) :=
    prodChartedSpace G.model G.carrier G.model G.carrier
  have h : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  refine {
    toIsManifold := inferInstance
    contMDiff_inv := fun x => analytic_of_smooth (h.contMDiff_inv x)
    contMDiff_mul := ?_ }
  have hm := h.contMDiff_mul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  exact fun x => analytic_of_smooth (hm x)

variable [C.Holomorphic]

theorem analyticAtlas : IsManifold 𝓘(ℂ,S.model × Y.model) ⊤ C.Space := by
  let _ := FiniteDimensional.completeSpace ℂ (S.model × Y.model)
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,S.model × Y.model)) he he').1
  let f := e.symm.trans e'
  have hf : ContDiffOn ℂ ∞ f f.source := by
    change ContDiffOn ℂ ∞ f (f.source ∩ range (id : S.model × Y.model → S.model × Y.model)) at h
    simpa only [Set.range_id,inter_univ] using h
  exact ((MultiComplexRegularity.differentiableOn_analyticOnNhd f.open_source
    (hf.differentiableOn (by simp))).contDiffOn f.open_source.uniqueDiffOn).mono fun _ hw => hw.1

def total : ComplexManifold.{u} where
  carrier := C.Space
  model := S.model × Y.model
  smoothAtlas := C.analyticAtlas

def projection : ComplexManifold.HolomorphicMap C.total S :=
  ⟨C.proj,C.holomorphic_proj⟩


omit [C.Holomorphic] in
include C in
theorem analyticAction :
    ContMDiff (ModelWithCorners.prod 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model) ⊤
      (fun z : G.carrier × Y.carrier => z.1 • z.2) := by
  let _ : ChartedSpace (G.model × Y.model) (G.carrier × Y.carrier) :=
    prodChartedSpace G.model G.carrier Y.model Y.carrier
  rw [← modelWithCornersSelf_prod]
  exact fun x => analytic_of_smooth (C.action_smooth x)

theorem analyticProduct (s : S.carrier) :
    ContMDiffOn 𝓘(ℂ,S.model × Y.model)
      (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model)) ⊤ (C.product s) (C.product s).source := by
  let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
    prodChartedSpace S.model S.carrier Y.model Y.carrier
  rw [← modelWithCornersSelf_prod]
  exact fun x hx => (analytic_of_smooth (C.forward ℂ s hx)).contMDiffWithinAt

theorem analyticInverse (s : S.carrier) :
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model))
      𝓘(ℂ,S.model × Y.model) ⊤ (C.product s).symm (C.product s).target := by
  let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
    prodChartedSpace S.model S.carrier Y.model Y.carrier
  rw [← modelWithCornersSelf_prod]
  exact fun x hx => (analytic_of_smooth (C.inverse ℂ s hx)).contMDiffWithinAt


/-- Local principal Higgs coefficients in the positive-orbit convention
of the principal-product gluing theorem. A coefficient θ for the inverse
action is represented here by −θ. -/
structure PrincipalField (C : Atlas D Y) where
  parameter : S.carrier → S.carrier → S.model →L[ℂ] G.model
  hol (j) (O : Set S.carrier) (hO : IsOpen O) (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn 𝓘(ℂ,S.model) (𝓘(ℂ,S.model)).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℂ,S.model) S.carrier)) O) :
    MDifferentiableOn 𝓘(ℂ,S.model) 𝓘(ℂ,G.model)
      (fun s => parameter j s (v s)) (O ∩ (C.frame j).dom)
  flat (j t) (ht : t ∈ (C.frame j).dom) (v w : S.model) :
    ⁅parameter j t v,parameter j t w⁆ = 0
  change (i j t) (hi : t ∈ (C.frame i).dom) (hj : t ∈ (C.frame j).dom) :
    (mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun g => MulAut.conj ((C.frame j).coord ((C.frame i).sec t)) g) 1).comp
      (parameter i t) = parameter j t

variable [Nonempty Y.carrier]

def principalProducts (Φ : C.PrincipalField) : PrincipalProductAtlas S C.total G Y where
  projection := C.projection
  surj := projection_surjective D Y
  submersive x := C.submersion ℂ x
  Index := S.carrier
  chart j := (C.product j).symm
  cover x := ⟨C.proj x,C.product_cover x⟩
  forwardHol := C.analyticInverse
  inverseHol := C.analyticProduct
  over j p hp := C.project_inverse j p hp.1
  transition i j t := (C.frame j).coord ((C.frame i).sec t)
  coordinates i j p hi hj := by
    have h : C.proj ((C.product i).symm p) ∈ (C.frame j).dom := hj
    rw [C.project_inverse i p hi.1] at h
    exact chart_transition D Y (C.frame i) C.action (C.frame j) p hi.1 h
  principal := Φ.parameter
  principalHol j O ho v hv := (Φ.hol j O ho v hv).mono (by
    rintro _ ⟨ht,x,hx,rfl⟩
    exact ⟨ht,hx⟩)
  principalFlat j x hx := Φ.flat j (C.proj x) hx
  principalChange i j x hi hj := Φ.change i j (C.proj x) hi hj


def glued (Φ : C.PrincipalField) : AssociatedHiggs.Atlas S C.total G.model := by
  let _ := analyticLie (D := D)
  exact (C.principalProducts Φ).toAtlas C.analyticAction

/-- The global holomorphic associated Higgs object of the first paper,
on the present quotient and projection. -/
def associatedObject (Φ : C.PrincipalField) : HiggsMorphisms.Object S :=
  AssociatedHiggs.object (C.glued Φ)

theorem field_in_frame (Φ : C.PrincipalField) (s : S.carrier) {x : C.Space}
    (hx : x ∈ (C.product s).source) (v : S.model) :
    (C.associatedObject Φ).theta x v =
      mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,S.model × Y.model)
        (fun t => (C.product s).symm (C.proj x,decode G 1 t • (C.product s x).2))
        0 (Φ.parameter s (C.proj x) v) := by
  have h := AssociatedHiggs.theta_in_frame (C.glued Φ) s (x := x) hx
  exact DFunLike.congr_fun h v

/-- In every reduction frame, the glued field has zero base component
and fiber component equal to the orbit derivative of the coefficient. -/
theorem field_velocity (Φ : C.PrincipalField) (s : S.carrier) {x : C.Space}
    (hx : x ∈ (C.product s).source) (v : S.model) :
    C.velocity ℂ s x ((C.associatedObject Φ).theta x v) =
      ((0 : S.model),show Y.model from mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model)
        (fun g : G.carrier => g • (C.product s x).2) 1 (Φ.parameter s (C.proj x) v)) := by
  let e := C.product s
  let p := fun g : G.carrier => g • (e x).2
  let k := fun t => (C.proj x,p (decode G 1 t))
  let f := e.symm ∘ k
  have hk : k 0 = e x := by simp only [k,p,decode_zero,one_smul]; rfl
  have hf : f 0 = x := by rw [show f 0 = e.symm (k 0) from rfl,hk,e.left_inv hx]
  have h₀ : k 0 ∈ e.target := hk.symm ▸ e.map_source hx
  have hp : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model) p :=
    C.action.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have h₁ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model) p (decode G 1 0)
      (mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model) p 1) := by
    rw [decode_zero]
    exact (hp 1).hasMFDerivAt
  have h₂ := (hasMFDerivAt_const (I := 𝓘(ℂ,G.model)) (I' := 𝓘(ℂ,S.model))
      (C.proj x) (0 : G.model)).prodMk (h₁.comp 0 (decode_derivative_zero G 1))
  have hd : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,S.model × Y.model) f 0 :=
    ((C.product_diff ℂ s).mdifferentiableAt_symm h₀).comp 0 h₂.mdifferentiableAt
  have he : HasMFDerivAt 𝓘(ℂ,S.model × Y.model)
      (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model))
      e (f 0) (C.velocity ℂ s x) := by
    rw [hf]
    exact ((C.product_diff ℂ s).mdifferentiableAt hx).hasMFDerivAt
  have heq : k =ᶠ[𝓝 0] e ∘ f := by
    have ht : ContinuousAt k 0 := h₂.continuousAt
    filter_upwards [ht.eventually (e.open_target.eventually_mem h₀)] with t ht'
    exact (e.right_inv ht').symm
  have h := ((he.comp 0 hd.hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv.symm.trans h₂.mfderiv
  rw [C.field_in_frame Φ s hx]
  exact DFunLike.congr_fun h (Φ.parameter s (C.proj x) v)

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
