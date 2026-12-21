import NonlinearBKNMorphism.Geometry.KahlerFibrations.RelativeSymplecticConnection
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-! # The orthogonal lift on the native relative tangent space -/

noncomputable section
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.RelativeSymplectic

variable {X S E B V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {x : X}

local instance realE : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
local instance realB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
local instance realV : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
local instance towerE : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
local instance towerB : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
local instance towerV : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

abbrev realProjection (f : X → S) (x : X) : E →L[ℝ] B :=
  (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x).restrictScalars ℝ

def VerticallyNondegenerate (p : E →L[ℝ] B) (ω : Form E) : Prop :=
  ∀ u : E, p u = 0 → (∀ v : E, p v = 0 → ω u v = 0) → u = 0

variable (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (hx : x ∈ a.chart.source)

/-- The derivative of the actual adapted chart, expressed with the base
coordinate first. -/
def realTangentFrame : E ≃L[ℝ] (B × V) :=
  let t := a.tangentFrame hx
  let real : E ≃L[ℝ] (V × B) :=
    ⟨t.toLinearEquiv.restrictScalars ℝ,t.continuous,t.symm.continuous⟩
  real.trans (ContinuousLinearEquiv.prodComm ℝ V B)

theorem realTangentFrame_projects (u : E) :
    (realTangentFrame a hx u).1 = realProjection (E := E) (B := B) f x u :=
  a.tangentFrame_snd hx u

private def pullbackForm (e : (B × V) →L[ℝ] E) (ω : Form E) : Form (B × V) :=
  ((ContinuousLinearMap.compL ℝ (B × V) E ℝ).flip e).comp (ω.comp e)

private theorem pullback_nondegenerate (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω) :
    FiberNondegenerate (pullbackForm (realTangentFrame a hx).symm.toContinuousLinearMap ω) := by
  intro v hv
  let e := realTangentFrame a hx
  let u := e.symm (0,v)
  have hu : realProjection (E := E) (B := B) f x u = 0 := by
    rw [← realTangentFrame_projects a hx]
    exact congrArg Prod.fst (e.apply_symm_apply (0,v))
  have zero := nondegenerate u hu (by
    intro w hw
    have q : e w = (0,(e w).2) := Prod.ext ((realTangentFrame_projects a hx w).trans hw) rfl
    have h := hv (e w).2
    change ω u (e.symm (0,(e w).2)) = 0 at h
    rw [← q,e.symm_apply_apply] at h
    exact h)
  have eq : ((0 : B),v) = (0 : B × V) := by
    calc
      _ = e u := (e.apply_symm_apply (0,v)).symm
      _ = 0 := by rw [zero,map_zero]
  exact congrArg Prod.snd eq

variable [FiniteDimensional ℝ V]

/-- The real symplectic lift in the actual tangent sequence. Its
definition uses an adapted chart, with independence following from the
intrinsic uniqueness theorem below. -/
def nativeHorizontalLift (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω) :
    Splittings.Splitting (realProjection (E := E) (B := B) f x).toLinearMap := by
  let e := realTangentFrame a hx
  let M := horizontalLift (pullbackForm e.symm.toContinuousLinearMap ω)
    (pullback_nondegenerate a hx ω nondegenerate)
  refine ⟨e.symm.toLinearEquiv.toLinearMap.comp M.toLinearMap,?_⟩
  intro b
  change realProjection (E := E) (B := B) f x (e.symm (M b)) = b
  rw [← realTangentFrame_projects a hx]
  change (e (e.symm (M b))).1 = b
  rw [e.apply_symm_apply]
  rfl

theorem nativeHorizontalLift_orthogonal (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (b : B) (v : E) (hv : realProjection (E := E) (B := B) f x v = 0) :
    ω ((nativeHorizontalLift a hx ω nondegenerate).val b) v = 0 := by
  let e := realTangentFrame a hx
  let Ω := pullbackForm e.symm.toContinuousLinearMap ω
  let h := pullback_nondegenerate a hx ω nondegenerate
  have q : e v = (0,(e v).2) := Prod.ext ((realTangentFrame_projects a hx v).trans hv) rfl
  have orth := horizontalLift_horizontal Ω h b (e v).2
  change ω (e.symm (horizontalLift Ω h b)) (e.symm (0,(e v).2)) = 0 at orth
  rw [← q,e.symm_apply_apply] at orth
  exact orth

private theorem horizontal_vector_unique {p : E →L[ℝ] B} {ω : Form E}
    (nondegenerate : VerticallyNondegenerate p ω) {u w : E} (over : p u = p w)
    (hu : ∀ v : E, p v = 0 → ω u v = 0) (hw : ∀ v : E, p v = 0 → ω w v = 0) :
    u = w := by
  apply sub_eq_zero.mp
  apply nondegenerate (u-w)
  · rw [map_sub,over,sub_self]
  · intro v hv
    rw [map_sub,ContinuousLinearMap.sub_apply,hu v hv,hw v hv,sub_self]

/-- The lift is independent of the adapted chart, since any real
splitting with the same vertical orthogonality must equal it. -/
theorem nativeHorizontalLift_unique (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (σ : Splittings.Splitting (realProjection (E := E) (B := B) f x).toLinearMap)
    (horizontal : ∀ b v, realProjection (E := E) (B := B) f x v = 0 → ω (σ.val b) v = 0) :
    σ = nativeHorizontalLift a hx ω nondegenerate := by
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  let L := nativeHorizontalLift a hx ω nondegenerate
  have over : realProjection (E := E) (B := B) f x (σ.val b) = realProjection (E := E) (B := B) f x (L.val b) :=
    (σ.property b).trans (L.property b).symm
  exact horizontal_vector_unique nondegenerate over (horizontal b)
    (nativeHorizontalLift_orthogonal a hx ω nondegenerate b)

/-- A real `(1,1)` form has a complex horizontal subspace. Its
orthogonal lift intertwines multiplication by i, which is the purity
condition for its complexification in the tangent sequence. -/
theorem nativeHorizontalLift_map_I_of_vertical_type11 (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (type11 : ∀ u v, realProjection (E := E) (B := B) f x v = 0 →
      ω (Complex.I • u) (Complex.I • v) = ω u v) (b : B) :
    (nativeHorizontalLift a hx ω nondegenerate).val (Complex.I • b) =
      Complex.I • (nativeHorizontalLift a hx ω nondegenerate).val b := by
  let L := nativeHorizontalLift a hx ω nondegenerate
  have mapI (u : E) : realProjection (E := E) (B := B) f x (Complex.I • u) = Complex.I • realProjection (E := E) (B := B) f x u :=
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x).map_smul Complex.I u
  have over₁ : realProjection (E := E) (B := B) f x (L.val (Complex.I • b)) = Complex.I • b :=
    L.property (Complex.I • b)
  have over₂ : realProjection (E := E) (B := B) f x (Complex.I • L.val b) = Complex.I • b :=
    (mapI (L.val b)).trans (congrArg (Complex.I • ·) (L.property b))
  apply horizontal_vector_unique nondegenerate (over₁.trans over₂.symm)
  · exact nativeHorizontalLift_orthogonal a hx ω nondegenerate (Complex.I • b)
  · intro v hv
    have hJ : Complex.I • -(Complex.I • v) = v := by
      rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
    have hz : realProjection (E := E) (B := B) f x (-(Complex.I • v)) = 0 := by rw [map_neg,mapI,hv,smul_zero,neg_zero]
    rw [← hJ,type11 _ _ hz]
    exact nativeHorizontalLift_orthogonal a hx ω nondegenerate b _ hz

/-- In particular a form of type `(1,1)` has a pure orthogonal lift. -/
theorem nativeHorizontalLift_map_I (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (type11 : ∀ u v, ω (Complex.I • u) (Complex.I • v) = ω u v) (b : B) :
    (nativeHorizontalLift a hx ω nondegenerate).val (Complex.I • b) =
      Complex.I • (nativeHorizontalLift a hx ω nondegenerate).val b :=
  nativeHorizontalLift_map_I_of_vertical_type11 a hx ω nondegenerate (fun u v _ => type11 u v) b

/-- The `(0,2)` component of the complexified real form,
evaluated on the conjugate parts of two real vectors. -/
def zeroTwoComponent (ω : Form E) (u v : E) : ℂ :=
  ⟨(ω u v - ω (Complex.I • u) (Complex.I • v)) / 4,
    (ω (Complex.I • u) v + ω u (Complex.I • v)) / 4⟩

/-- Lemma 4.6 on the actual tangent sequence. If the fiber form has
type `(1,1)`, the orthogonal lift is pure precisely when the `(0,2)`
component vanishes with one vertical argument. -/
theorem nativeHorizontalLift_map_I_iff_zeroTwo (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (fiber_type11 : ∀ u v, realProjection (E := E) (B := B) f x u = 0 →
      realProjection (E := E) (B := B) f x v = 0 → ω (Complex.I • u) (Complex.I • v) = ω u v) :
    (∀ b : B, (nativeHorizontalLift a hx ω nondegenerate).val (Complex.I • b) =
      Complex.I • (nativeHorizontalLift a hx ω nondegenerate).val b) ↔
    (∀ u v, realProjection (E := E) (B := B) f x v = 0 → zeroTwoComponent ω u v = 0) := by
  let p := realProjection (E := E) (B := B) f x
  let L := nativeHorizontalLift a hx ω nondegenerate
  have mapI (u : E) : p (Complex.I • u) = Complex.I • p u :=
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x).map_smul Complex.I u
  have vertical_I (u : E) (hu : p u = 0) : p (Complex.I • u) = 0 := by rw [mapI,hu,smul_zero]
  constructor
  · intro commute
    have type11 (u v : E) (hv : p v = 0) : ω (Complex.I • u) (Complex.I • v) = ω u v := by
      let h := L.val (p u)
      have proj : p h = p u := L.property (p u)
      have ver : p (u-h) = 0 := by rw [map_sub,proj,sub_self]
      have orth : ω h v = 0 := nativeHorizontalLift_orthogonal a hx ω nondegenerate (p u) v hv
      have orthI : ω (Complex.I • h) (Complex.I • v) = 0 := by
        change ω (Complex.I • L.val (p u)) (Complex.I • v) = 0
        rw [← commute]
        exact nativeHorizontalLift_orthogonal a hx ω nondegenerate _ _ (vertical_I v hv)
      have e := fiber_type11 (u-h) v ver hv
      simpa only [smul_sub,map_sub,ContinuousLinearMap.sub_apply,orth,orthI,sub_zero] using e
    intro u v hv
    have h₁ := type11 u v hv
    have h₂ := type11 u (Complex.I • v) (vertical_I v hv)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h₂
    apply Complex.ext
    · change (ω u v - ω (Complex.I • u) (Complex.I • v)) / 4 = 0
      rw [h₁,sub_self,zero_div]
    · change (ω (Complex.I • u) v + ω u (Complex.I • v)) / 4 = 0
      rw [← h₂,add_neg_cancel,zero_div]
  · intro vanish
    apply nativeHorizontalLift_map_I_of_vertical_type11 a hx ω nondegenerate
    intro u v hv
    have h : (ω u v - ω (Complex.I • u) (Complex.I • v)) / 4 = 0 :=
      congrArg Complex.re (vanish u v hv)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))).symm

/-- The `(1,0)` lift associated to a real `(1,1)` form, as a
complex-linear splitting of the actual holomorphic tangent sequence. -/
def nativeComplexHorizontalLift (ω : Form E)
    (nondegenerate : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (type11 : ∀ u v, ω (Complex.I • u) (Complex.I • v) = ω u v) :
    TangentSequence.HorizontalLift (E := E) (B := B) f x := by
  let L := nativeHorizontalLift a hx ω nondegenerate
  refine ⟨{ toFun := L.val
            map_add' := L.val.map_add
            map_smul' := ?_ },L.property⟩
  intro c b
  change L.val (c • b) = c • L.val b
  erw [complex_smul_split (E := B) c b,complex_smul_split (E := E) c (L.val b),map_add,map_smul,map_smul]
  exact congrArg (fun v => c.re • L.val b + c.im • v)
    (nativeHorizontalLift_map_I a hx ω nondegenerate type11 b)

end NonlinearHodge.PaperGeometry.RelativeSymplectic
