import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdaptedMetric

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence,
arXiv:2602.13838v3, §5, Definition 5.1, source line 1818.

We use the differentiable-family description of complex fiber bundles
from the preliminaries. The real bundle charts allow the complex
structures of the fibers to vary smoothly. The direct image consists
of smooth vertical fields holomorphic on each complex fiber.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition55
open TopologicalSpace Filter
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.NonlinearHarmonicMetrics.Definition51

universe u

/-- The finite-dimensional complex manifold conventions of the family. -/
theorem manifold_conventions (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧
    IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier ∧
    T2Space M.carrier ∧ SecondCountableTopology M.carrier :=
  ⟨M.finiteModel, M.smoothAtlas, M.hausdorff, M.countableBasis⟩

/-- Both directions of a complex coordinate chart are differentiable
on their respective domains. -/
theorem chart_differentiable (M : ComplexManifold.{u}) (p : M.carrier) :
    (∀ x : M.carrier, x ∈ (chartAt M.model p).source →
      MDifferentiableAt 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
        (fun y : M.carrier => chartAt M.model p y) x) ∧
    (∀ z : M.model, z ∈ (chartAt M.model p).target →
      MDifferentiableAt 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
        (fun w : M.model => (chartAt M.model p).symm w) z) := by
  letI : IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier := M.smoothAtlas
  constructor
  · intro x hx
    exact mdifferentiableAt_atlas (I := 𝓘(ℂ, M.model))
      (ChartedSpace.chart_mem_atlas p) hx
  · intro z hz
    exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, M.model))
      (ChartedSpace.chart_mem_atlas p) hz

/-- Restriction of scalars in charts with the same complex model. -/
theorem real_differentiable_of_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
    {g : A → B} {x : A}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) g x) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  exact ⟨h.1, h.2.restrictScalars ℝ⟩

/-- The chain rule applied to a local left inverse. The explicit image
point allows the two derivatives to be evaluated in their own charts. -/
theorem derivative_left_inverse
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B]
    {g : A → B} {k : B → A} {x : A} {y : B}
    (hg : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g x)
    (hk : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) k y)
    (hxy : g x = y) (hkg : k ∘ g =ᶠ[𝓝 x] (_root_.id : A → A))
    (v : E) :
    (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) k y
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) g x v) : E) = v := by
  subst y
  have hd : (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) k (g x)).comp
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) g x) =
      ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, E) x) := by
    have hc : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (k ∘ g) x =
        (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) k (g x)).comp
          (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) g x) :=
      mfderiv_comp x hk hg
    rw [← hc]
    have hi : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (_root_.id : A → A) x =
        ContinuousLinearMap.id 𝕜 (TangentSpace 𝓘(𝕜, E) x) := mfderiv_id
    rw [← hi]
    apply Filter.EventuallyEq.mfderiv_eq
    exact hkg
  exact DFunLike.congr_fun hd v

/-- Components of a base tangent vector in a complex chart. -/
def baseCoord (M : ComplexManifold.{u}) (p s : M.carrier)
    (v : TangentSpace 𝓘(ℂ, M.model) s) : M.model :=
  mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
    (fun x : M.carrier => chartAt M.model p x) s v

/-- The tangent vector with prescribed base chart components. -/
def baseLift (M : ComplexManifold.{u}) (p s : M.carrier)
    (b : M.model) : TangentSpace 𝓘(ℂ, M.model) s :=
  let c := chartAt M.model p
  mfderiv 𝓘(ℂ, M.model) 𝓘(ℂ, M.model)
    (fun z : M.model => c.symm z) (c s) b

theorem base_coordinates_inverse (M : ComplexManifold.{u}) (p s : M.carrier)
    (hs : s ∈ (chartAt M.model p).source) :
    Function.LeftInverse (baseLift M p s) (baseCoord M p s) ∧
    Function.LeftInverse (baseCoord M p s) (baseLift M p s) := by
  let c := chartAt M.model p
  have ht : c s ∈ c.target := c.map_source hs
  have hd := (chart_differentiable M p).1 s hs
  have hi := (chart_differentiable M p).2 (c s) ht
  have hl : (fun z : M.model => c.symm z) ∘ (fun x : M.carrier => c x)
      =ᶠ[𝓝 s] (_root_.id : M.carrier → M.carrier) :=
    Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hs)
      (fun _ h => c.left_inv h)
  have hr : (fun x : M.carrier => c x) ∘ (fun z : M.model => c.symm z)
      =ᶠ[𝓝 (c s)] (_root_.id : M.model → M.model) :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds ht)
      (fun _ h => c.right_inv h)
  exact ⟨fun v => derivative_left_inverse hd hi rfl hl v,
    fun b => derivative_left_inverse hi hd (c.left_inv hs) hr b⟩

/-- The imported real trivializations and their inverses are smooth
for the underlying real models. -/
theorem real_diffeomorphism_iff (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) :
    RealDiffeomorphism X Y e ↔
      letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
      letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
      ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model) ∞ (fun x : X.carrier => e x) ∧
      ContMDiff 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) ∞ (fun y : Y.carrier => e.symm y) :=
  Iff.rfl

/-- The two imported maps are precisely the real differentials of the
fiber coordinate map and its inverse. -/
theorem fiber_differential_formulas (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z : Y.model) :
    letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    let c := chartAt Y.model p
    let k := fun w : Y.model => e.symm (c.symm w)
    (∀ v : X.model, fromFiber X Y e p z v =
      (mfderiv 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model)
        (fun x : X.carrier => c (e x)) (k z) v : Y.model)) ∧
    (∀ a : Y.model, toFiber X Y e p z a =
      (mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) k z a : X.model)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Both inverse laws for the real fiber coordinate differentials.
The domain restriction is essential because a chart is partial. -/
theorem fiber_differentials_inverse (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (he : RealDiffeomorphism X Y e)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target) :
    Function.LeftInverse (toFiber X Y e p z) (fromFiber X Y e p z) ∧
    Function.LeftInverse (fromFiber X Y e p z) (toFiber X Y e p z) := by
  letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let c := chartAt Y.model p
  let g : X.carrier → Y.model := fun x => c (e x)
  let k : Y.model → X.carrier := fun w => e.symm (c.symm w)
  have hx : e (k z) ∈ c.source := by
    change e (e.symm (c.symm z)) ∈ c.source
    rw [e.apply_symm_apply]
    exact c.symm.map_source hz
  have hgk : g (k z) = z := by
    change c (e (e.symm (c.symm z))) = z
    rw [e.apply_symm_apply, c.right_inv hz]
  have hsm := (real_diffeomorphism_iff X Y e).mp he
  have de : MDifferentiableAt 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model)
      (fun x : X.carrier => e x) (k z) :=
    (hsm.1 (k z)).mdifferentiableAt (by simp)
  have dei : MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model)
      (fun y : Y.carrier => e.symm y) (c.symm z) :=
    (hsm.2 (c.symm z)).mdifferentiableAt (by simp)
  have dc : MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model)
      (fun y : Y.carrier => c y) (e (k z)) :=
    real_differentiable_of_complex ((chart_differentiable Y p).1 _ hx)
  have dci : MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model)
      (fun w : Y.model => c.symm w) z :=
    real_differentiable_of_complex ((chart_differentiable Y p).2 z hz)
  have dg : MDifferentiableAt 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model) g (k z) :=
    dc.comp (k z) de
  have dk : MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) k z :=
    dei.comp z dci
  have hl : k ∘ g =ᶠ[𝓝 (k z)] (_root_.id : X.carrier → X.carrier) := by
    have hpre : (fun x : X.carrier => e x) ⁻¹' c.source ∈ 𝓝 (k z) :=
      de.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)
    refine Filter.eventuallyEq_of_mem hpre ?_
    intro x h
    change e x ∈ c.source at h
    change e.symm (c.symm (c (e x))) = x
    rw [c.left_inv h, e.symm_apply_apply]
  have hr : g ∘ k =ᶠ[𝓝 z] (_root_.id : Y.model → Y.model) := by
    refine Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hz) ?_
    intro w hw
    change c (e (e.symm (c.symm w))) = w
    rw [e.apply_symm_apply, c.right_inv hw]
  exact ⟨fun v => derivative_left_inverse dg dk hgk hl v,
    fun a => derivative_left_inverse dk dg rfl hr a⟩

/-- The imported vertical complex structure is transported by the
real coordinate differentials in the indicated order. -/
theorem productJ_formula (X Y : ComplexManifold.{u})
    (e : X.carrier ≃ Y.carrier) (p : Y.carrier) (z a : Y.model) :
    productJ X Y e p z a =
      fromFiber X Y e p z
        (verticalJ X (fiberPoint X Y e p z) (toFiber X Y e p z a)) :=
  rfl

section Contraction

variable (V W : Type u) [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The rank-one complex-linear map associated with a covector and vector. -/
def covectorTimesVector :
    (V →ₗ[ℂ] ℂ) →ₗ[ℂ] W →ₗ[ℂ] V →ₗ[ℂ] W where
  toFun l :=
    { toFun := fun w => l.smulRight w
      map_add' := by
        intro w z
        apply LinearMap.ext
        intro v
        exact smul_add (l v) w z
      map_smul' := by
        intro c w
        apply LinearMap.ext
        intro v
        exact smul_comm (l v) c w }
  map_add' := by
    intro l m
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    exact add_smul (l v) (m v) w
  map_smul' := by
    intro c l
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    exact (smul_smul c (l v) w).symm

variable {V W}

/-- Contraction of the covariant factor of a complex tensor. -/
def tensorAction :
    TensorProduct ℂ (V →ₗ[ℂ] ℂ) W →ₗ[ℂ] (V →ₗ[ℂ] W) :=
  TensorProduct.lift (covectorTimesVector V W)

theorem tensorAction_tmul (l : V →ₗ[ℂ] ℂ) (w : W) (v : V) :
    tensorAction (TensorProduct.tmul ℂ l w) v = l v • w := by
  simp [tensorAction]
  rfl

end Contraction

variable {S : ComplexManifold.{u}}

/-- On an overlap the change of fiber variables is jointly real smooth
in the base point and the fiber point. Interchanging the indices gives
the inverse transition. This unfolds the family's SmoothChange condition. -/
theorem smooth_transitions (f : ComplexFamily S) (i j : S.carrier) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ t : S.carrier × f.typical.carrier → f.typical.carrier,
      ContMDiffOn
        (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, f.typical.model) ∞ t
        {r | r.1 ∈ f.patch i ∩ f.patch j} ∧
      ∀ (s : S.carrier) (hi : s ∈ f.patch i) (hj : s ∈ f.patch j)
        (y : f.typical.carrier),
        t (s, y) = f.trivialize j s hj ((f.trivialize i s hi).symm y) :=
  f.overlaps i j

/-- The SmoothCoordinate condition on the vertical J gives smooth
coefficients for every constant real coordinate vector. The formula
productJ_formula identifies the corresponding conjugated endomorphism. -/
theorem smooth_vertical_structure (f : ComplexFamily S) (i : S.carrier)
    (q : f.typical.carrier) (a : f.typical.model) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ t : S.carrier × f.typical.model → f.typical.model,
      ContMDiffOn
        (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, f.typical.model) ∞ t
        {r | r.1 ∈ f.patch i ∧ r.2 ∈ (chartAt f.typical.model q).target} ∧
      ∀ (s : S.carrier) (hs : s ∈ f.patch i) (z : f.typical.model),
        z ∈ (chartAt f.typical.model q).target →
        t (s, z) = productJ (f.fiber s) f.typical
          (f.trivialize i s hs) q z a :=
  f.smoothJ i q a

/-- Every vector is recovered from its real coordinate components.
The required real diffeomorphism is supplied by the family itself. -/
theorem fiber_coordinate_iff (f : ComplexFamily S) (i s : S.carrier)
    (hs : s ∈ f.patch i) (q : f.typical.carrier) (z : f.typical.model)
    (hz : z ∈ (chartAt f.typical.model q).target)
    (a : f.typical.model) (v : (f.fiber s).model) :
    a = fromFiber (f.fiber s) f.typical (f.trivialize i s hs) q z v ↔
    v = toFiber (f.fiber s) f.typical (f.trivialize i s hs) q z a := by
  let e := f.trivialize i s hs
  have hi := fiber_differentials_inverse (f.fiber s) f.typical e
    (f.fiberSmooth i s hs) q z hz
  constructor
  · intro h
    exact ((congrArg (toFiber (f.fiber s) f.typical e q z) h).trans
      (hi.1 v)).symm
  · intro h
    exact ((congrArg (fromFiber (f.fiber s) f.typical e q z) h).trans
      (hi.2 a)).symm

/-- At x = (s,y) the two tensor factors are the complex dual of T_s S
and the tangent space of the complex fiber X_s at y. -/
abbrev HiggsTensorAt (f : ComplexFamily S) (x : FamilyTotal f) :=
  TensorProduct ℂ (TangentSpace 𝓘(ℂ, S.model) x.1 →ₗ[ℂ] ℂ)
    (TangentSpace 𝓘(ℂ, (f.fiber x.1).model) x.2)

/-- The product coordinate domains cover the whole total space. -/
theorem productCoordinates_cover (f : ComplexFamily S) (x : FamilyTotal f) :
    ∃ (i p : S.carrier) (q : f.typical.carrier) (h : x.1 ∈ f.patch i)
        (z : f.typical.model),
      IsOpen (f.patch i) ∧
      x.1 ∈ (chartAt S.model p).source ∧
      z ∈ (chartAt f.typical.model q).target ∧
      fiberPoint (f.fiber x.1) f.typical (f.trivialize i x.1 h) q z = x.2 := by
  let e := f.trivialize x.1 x.1 (f.covers x.1)
  let q := e x.2
  let c := chartAt f.typical.model q
  have hq : q ∈ c.source := mem_chart_source f.typical.model q
  refine ⟨x.1, x.1, q, f.covers x.1, c q, f.patchOpen x.1,
    mem_chart_source S.model x.1, c.map_source hq, ?_⟩
  change e.symm (c.symm (c q)) = x.2
  rw [c.left_inv hq]
  exact e.symm_apply_apply x.2

/-- The actual vertical tangent vector obtained by contraction at the
point represented by (s,z) in the given product chart. -/
def patchContraction (f : ComplexFamily S)
    (t : (x : FamilyTotal f) → HiggsTensorAt f x)
    (i s : S.carrier) (hs : s ∈ f.patch i)
    (q : f.typical.carrier) (z : f.typical.model)
    (v : TangentSpace 𝓘(ℂ, S.model) s) : (f.fiber s).model :=
  let y := fiberPoint (f.fiber s) f.typical (f.trivialize i s hs) q z
  tensorAction (t ⟨s, y⟩) v

/-- Smoothness of a section of the pullback cotangent tensor vertical
 tangent bundle in the real product atlas.

Finite dimensionality identifies the tensor fiber with the complex-linear
maps by contraction. In every chart the coefficient operator is jointly
smooth in the base and fiber variables. Its source components use the
complex base chart differential. Its target components use the real
fiber chart differential, allowing the vertical complex structure to vary.
Both component maps have the inverse laws proved above. -/
def SmoothHiggsTensor (f : ComplexFamily S)
    (t : (x : FamilyTotal f) → HiggsTensorAt f x) : Prop :=
  ∀ (i p : S.carrier) (q : f.typical.carrier),
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ a : S.carrier × f.typical.model → (S.model →L[ℝ] f.typical.model),
      ContMDiffOn
        (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, (S.model →L[ℝ] f.typical.model)) ∞ a
        {r | r.1 ∈ f.patch i ∧ r.1 ∈ (chartAt S.model p).source ∧
          r.2 ∈ (chartAt f.typical.model q).target} ∧
      ∀ (s : S.carrier) (hs : s ∈ f.patch i),
        s ∈ (chartAt S.model p).source →
        ∀ z : f.typical.model, z ∈ (chartAt f.typical.model q).target →
          ∀ v : TangentSpace 𝓘(ℂ, S.model) s,
            a (s, z) (baseCoord S p s v) =
              fromFiber (f.fiber s) f.typical (f.trivialize i s hs) q z
                (patchContraction f t i s hs q z v)

/-- Li–Sheng, Definition 5.1, first sentence. An almost Higgs field is
a global smooth section of f* T*S ⊗ T_{X/S}. -/
structure AlmostHiggsField (f : ComplexFamily S) where
  value : (x : FamilyTotal f) → HiggsTensorAt f x
  smooth : SmoothHiggsTensor f value

variable {f : ComplexFamily S}

/-- Contract the tensor against a base tangent vector to obtain a field
along the corresponding complex fiber. -/
def AlmostHiggsField.contract (θ : AlmostHiggsField f) (s : S.carrier) :
    TangentSpace 𝓘(ℂ, S.model) s →ₗ[ℂ] FiberField (f.fiber s) where
  toFun v y := tensorAction (θ.value ⟨s, y⟩) v
  map_add' := by
    intro v w
    funext y
    exact map_add (tensorAction (θ.value ⟨s, y⟩)) v w
  map_smul' := by
    intro c v
    funext y
    exact map_smul (tensorAction (θ.value ⟨s, y⟩)) c v

/-- The type (1,0) condition intertwines multiplication by i on the
base with the complex structure of the vertical tangent space. -/
theorem AlmostHiggsField.contract_I (θ : AlmostHiggsField f)
    (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s)
    (y : (f.fiber s).carrier) :
    θ.contract s (Complex.I • v) y =
      verticalJ (f.fiber s) y (θ.contract s v y) :=
  congrFun (map_smul (θ.contract s) Complex.I v) y

/-- Li–Sheng, Definition 5.1, second sentence. The direct-image
condition requires holomorphicity on each complex fiber after every
base tangent contraction. Smoothness is already part of θ. -/
def AlmostHiggsField.IsRelativelyHolomorphic (θ : AlmostHiggsField f) : Prop :=
  ∀ (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s),
    HolomorphicField (f.fiber s) (θ.contract s v)

/-- In complex fiber charts the contracted field has complex
differentiable coefficients. There is no base holomorphicity or
bracket integrability requirement in Definition 5.1. -/
theorem AlmostHiggsField.relative_iff_in_charts (θ : AlmostHiggsField f) :
    θ.IsRelativelyHolomorphic ↔
      ∀ (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s)
        (p : (f.fiber s).carrier),
        let e := chartAt (f.fiber s).model p
        DifferentiableOn ℂ
          (fun z : (f.fiber s).model =>
            (mfderiv 𝓘(ℂ, (f.fiber s).model) 𝓘(ℂ, (f.fiber s).model)
              (fun y : (f.fiber s).carrier => e y) (e.symm z)
              (tensorAction (θ.value ⟨s, e.symm z⟩) v) : (f.fiber s).model))
          e.target :=
  Iff.rfl

/-- A local description of direct-image-valued (1,0)-forms using
coordinate directions b on the base. The smooth coefficient operator
reconstructs the actual vertical field by the differential of the
inverse fiber chart. Every such field is holomorphic on its fiber.
This description uses the inverse coordinate maps in both factors. -/
def HasDirectImageCoefficients (f : ComplexFamily S)
    (t : (x : FamilyTotal f) → HiggsTensorAt f x) : Prop :=
  ∀ (i p : S.carrier) (q : f.typical.carrier),
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ a : S.carrier × f.typical.model → (S.model →L[ℝ] f.typical.model),
      ContMDiffOn
        (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, (S.model →L[ℝ] f.typical.model)) ∞ a
        {r | r.1 ∈ f.patch i ∧ r.1 ∈ (chartAt S.model p).source ∧
          r.2 ∈ (chartAt f.typical.model q).target} ∧
      ∀ (s : S.carrier) (hs : s ∈ f.patch i),
        s ∈ (chartAt S.model p).source →
        ∀ b : S.model,
          HolomorphicField (f.fiber s)
            (fun y => tensorAction (t ⟨s, y⟩) (baseLift S p s b)) ∧
          ∀ z : f.typical.model, z ∈ (chartAt f.typical.model q).target →
            patchContraction f t i s hs q z (baseLift S p s b) =
              toFiber (f.fiber s) f.typical (f.trivialize i s hs) q z
                (a (s, z) b)

/-- The space A^{1,0}(S,f_* T_{X/S}) in the ambient space of sections
of the pullback cotangent tensor vertical tangent bundle. -/
def directImageForms (f : ComplexFamily S) :
    Set ((x : FamilyTotal f) → HiggsTensorAt f x) :=
  {t | HasDirectImageCoefficients f t}

/-- For an arbitrary section, direct-image membership is equivalent to
joint smoothness and fiberwise holomorphicity. The two implications use
the inverse differential identities to pass between coordinate expansion
and contraction. No smoothness assumption on t is needed for this lemma. -/
theorem mem_directImageForms_iff (f : ComplexFamily S)
    (t : (x : FamilyTotal f) → HiggsTensorAt f x) :
    t ∈ directImageForms f ↔
      SmoothHiggsTensor f t ∧
      ∀ (s : S.carrier) (v : TangentSpace 𝓘(ℂ, S.model) s),
        HolomorphicField (f.fiber s) (fun y => tensorAction (t ⟨s, y⟩) v) := by
  change HasDirectImageCoefficients f t ↔ _
  constructor
  · intro h
    constructor
    · intro i p q
      obtain ⟨a, ha, hc⟩ := h i p q
      refine ⟨a, ha, ?_⟩
      intro s hs hp z hz v
      have hv := (hc s hs hp (baseCoord S p s v)).2 z hz
      rw [(base_coordinates_inverse S p s hp).1 v] at hv
      exact (fiber_coordinate_iff f i s hs q z hz _ _).2 hv
    · intro s v
      obtain ⟨y⟩ := f.fiberNonempty s
      let q := f.trivialize s s (f.covers s) y
      obtain ⟨_a, _ha, hc⟩ := h s s q
      have hp := mem_chart_source S.model s
      have hv := (hc s (f.covers s) hp (baseCoord S s s v)).1
      rw [(base_coordinates_inverse S s s hp).1 v] at hv
      exact hv
  · intro h i p q
    obtain ⟨a, ha, hc⟩ := h.1 i p q
    refine ⟨a, ha, ?_⟩
    intro s hs hp b
    refine ⟨h.2 s (baseLift S p s b), ?_⟩
    intro z hz
    have hv := hc s hs hp z hz (baseLift S p s b)
    rw [(base_coordinates_inverse S p s hp).2 b] at hv
    exact (fiber_coordinate_iff f i s hs q z hz _ _).1 hv

/-- The exact direct-image membership formulation of the second
sentence of Definition 5.1. -/
theorem AlmostHiggsField.relative_iff_mem (θ : AlmostHiggsField f) :
    θ.IsRelativelyHolomorphic ↔ θ.value ∈ directImageForms f := by
  constructor
  · intro h
    exact (mem_directImageForms_iff f θ.value).2 ⟨θ.smooth, h⟩
  · intro h
    exact ((mem_directImageForms_iff f θ.value).1 h).2

end NzLean.NonlinearHarmonicMetrics.Definition51

end
