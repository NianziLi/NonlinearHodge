import ComplexFiberBundle.Geometry.HodgeVariation.CharacterChartOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTotalComplex

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.CharacterChart

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
    {x : D.total.carrier} {M W : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (k : CharacterChart D M W) (r : NativeReconstruction D x)

local notation "πR" => LinearMap.restrictScalars ℝ (TangentSequence.projection (E := D.total.model)
  (B := S.model) D.projection x)

/-- The comparison derivative in marked de Rham product coordinates. -/
def differential (x : D.total.carrier) : D.total.model →ₗ[ℝ] S.model × W := by
  let p' := (TangentSequence.projection (E := D.total.model) (B := S.model)
    D.projection x).restrictScalars ℝ
  let p : D.total.model →ₗ[ℝ] S.model := p'
  exact p.prod k.rate

def vertical (x : D.total.carrier) : NativeVertical D x →ₗ[ℝ] W := by
  let j : NativeVertical D x →ₗ[ℝ] D.total.model := (NativeVertical D x).subtype.restrictScalars ℝ
  exact k.rate.comp j

theorem horizontal (hk : k.Reads r) (μ : S.model) :
    k.differential x (r.gm.val μ) = (μ,0) :=
  Prod.ext (r.gm.property μ) (hk.stationary μ)

theorem differential_complex (hk : k.Reads r) (v : D.total.model) :
    k.differential x (r.totalA v) = (Complex.I • (k.differential x v).1,
      k.fiberA 0 (k.differential x v).2) := by
  refine Prod.ext (r.totalA_projects v) ?_
  change k.rate (r.totalA v) = k.fiberA 0 (k.rate v)
  have hv : k.rate (r.verticalPart v).val = k.rate v := by
    change k.rate (v - (show D.total.model from r.gm.val (πR v))) = _
    erw [map_sub,hk.stationary,sub_zero]
  erw [r.totalA_apply,map_add,hk.stationary,zero_add,hk.rotation,hv]

theorem differential_bijective (hk : k.Reads r) (hr : r.Laws)
    (hs : Function.Surjective (k.vertical x)) : Function.Bijective (k.differential x) := by
  constructor
  · intro v w he
    have hb : πR v = πR w := congrArg Prod.fst he
    have h : (⟨v-w,by
        change πR (v-w) = 0
        erw [map_sub,hb,sub_self]⟩ : NativeVertical D x) = 0 := by
      apply hk.vertical_injective hr
      change k.rate (v-w) = k.rate 0
      rw [map_sub,show k.rate v = k.rate w from congrArg Prod.snd he,sub_self,map_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val h)
  · rintro ⟨μ,w⟩
    obtain ⟨v,rfl⟩ := hs w
    refine ⟨r.gm.val μ + v.val,?_⟩
    have e : k.differential x v.val = (0,k.vertical x v) := Prod.ext v.property rfl
    erw [map_add,k.horizontal r hk,e]
    exact Prod.ext (add_zero μ) (zero_add _)

def beta (hr : r.Laws) (hk : k.Reads r) (hs : Function.Surjective (k.vertical x)) :
    W ≃ₗ[ℝ] NativeVertical D x :=
  (LinearEquiv.ofBijective (k.vertical x) ⟨hk.vertical_injective hr,hs⟩).symm.trans hr.twist

theorem beta_vertical (hr : r.Laws) (hk : k.Reads r)
    (hs : Function.Surjective (k.vertical x)) (v : NativeVertical D x) :
    k.beta r hr hk hs (k.vertical x v) = hr.twist v := by
  let e := LinearEquiv.ofBijective (k.vertical x) ⟨hk.vertical_injective hr,hs⟩
  exact congrArg hr.twist (e.symm_apply_apply v)

theorem beta_complex (hr : r.Laws) (hk : k.Reads r)
    (hs : Function.Surjective (k.vertical x)) (w : W) :
    k.beta r hr hk hs (k.fiberA 0 w) = Complex.I • k.beta r hr hk hs w := by
  obtain ⟨v,rfl⟩ := hs w
  have hv : k.vertical x (r.A v) = k.fiberA 0 (k.vertical x v) := hk.rotation v
  rw [← hv,k.beta_vertical,k.beta_vertical,hr.twist_linear]

theorem beta_metric (hr : r.Laws) (hk : k.Reads r)
    (hs : Function.Surjective (k.vertical x)) (v w : W) :
    r.metric (k.beta r hr hk hs v) (k.beta r hr hk hs w) =
      k.form v (k.fiberA 0 w) := by
  obtain ⟨v,rfl⟩ := hs v
  obtain ⟨w,rfl⟩ := hs w
  rw [k.beta_vertical,k.beta_vertical,hr.twist_isometry,hk.metric,hk.rotation]
  rfl

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.CharacterChart
end