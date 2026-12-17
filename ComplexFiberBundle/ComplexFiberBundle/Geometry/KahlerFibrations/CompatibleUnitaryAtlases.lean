import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ComplexFiberBundle.Geometry.ChernConnections.ChernConnection
import ComplexFiberBundle.Geometry.ChernConnections.ChernUnitaryChart
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldGluing
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberwiseRiemannianMetric

/-
Li–Sheng, arXiv 2602.13838v3, Definition 4.11, source line 1585.

Definition 4.1 supplies the underlying smooth surjective bundle projection.
The unitary frames give the fiber complex structures and metric through
holomorphic isometric changes of trivialization. The manifold hypotheses
restrict the atlas definitions to finite-dimensional Hausdorff second
countable manifolds.

The complexification, pushforward and right logarithmic derivative use
the constructions in PaperGeometry. The common collection of unitary
charts may be the union of the two atlases under comparison.

This supplies the atlas conditions for Proposition 4.12. Its Chern
connection construction additionally needs the Dolbeault coefficients
and their transformation law. The family geometry, moduli spaces and
nonabelian Hodge comparison for Theorem 1.16 (= 6.32) remain separate.
-/

noncomputable section

open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection

namespace NzLean.RelativelyKahlerFibrations.Definition411

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

section MixedDerivatives

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem fixFirst (a : B) (z : V) :
    HasFDerivAt (fun w : V => (a,w)) (ContinuousLinearMap.inr ℝ B V) z := by
  have h : HasFDerivAt (fun _ : V => a) (0 : V →L[ℝ] B) z :=
    hasFDerivAt_const _ _
  exact h.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt

private theorem fixSecond (a : B) (z : V) :
    HasFDerivAt (fun t : B => (t,z)) (ContinuousLinearMap.inl ℝ B V) a := by
  have h : HasFDerivAt (fun _ : B => z) (0 : B →L[ℝ] V) a :=
    hasFDerivAt_const _ _
  exact (ContinuousLinearMap.id ℝ B).hasFDerivAt.prodMk h

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private theorem fiberScalar (F : B × V → V) (q : B × V)
    (hf : DifferentiableAt ℂ (fun z => F (q.1,z)) q.2) (c : ℂ) (w : V) :
    fderiv ℝ F q (0,c • w) = c • fderiv ℝ F q (0,w) := by
  by_cases h : DifferentiableAt ℝ F q
  · have he : (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V) =
        (fderiv ℂ (fun z => F (q.1,z)) q.2).restrictScalars ℝ :=
      (h.hasFDerivAt.comp q.2 (fixFirst q.1 q.2)).unique
        (hf.hasFDerivAt.restrictScalars ℝ)
    change ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V)) (c • w) =
      c • ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ B V)) w
    rw [he]
    exact map_smul (fderiv ℂ (fun z => F (q.1,z)) q.2) c w
  · simp [fderiv_zero_of_not_differentiableAt h]

/-- Differentiate the fiber Cauchy–Riemann equations in a real parameter
and interchange the derivatives by symmetry of the second derivative. -/
private theorem parameterDerivativeHolomorphic (F : B × V → V) (a b : B) (z : V)
    (hF : ContDiffAt ℝ ∞ F (a,z))
    (hol : ∀ᶠ q : B × V in 𝓝 (a,z),
      DifferentiableAt ℂ (fun w => F (q.1,w)) q.2) :
    DifferentiableAt ℂ (fun w : V => fderiv ℝ F (a,w) (b,0)) z := by
  let D := fderiv ℝ (fderiv ℝ F) (a,z)
  let ev (u : B × V) : ((B × V) →L[ℝ] V) →L[ℝ] V :=
    ContinuousLinearMap.apply ℝ V u
  have hd' : ContDiffAt ℝ 1 (fderiv ℝ F) (a,z) :=
    hF.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ F) D (a,z) :=
    (hd'.differentiableAt (by simp)).hasFDerivAt
  have symmD : ∀ u v : B × V, D u v = D v u :=
    hF.isSymmSndFDerivAt (by simp)
  have de (u : B × V) : HasFDerivAt (fun q => fderiv ℝ F q u)
      ((ev u).comp D) (a,z) :=
    (ev u).hasFDerivAt.comp (a,z) hd
  let L : V →L[ℝ] V :=
    ((ev (b,0)).comp D).comp (ContinuousLinearMap.inr ℝ B V)
  have hr : HasFDerivAt (fun w : V => fderiv ℝ F (a,w) (b,0)) L z :=
    (de (b,0)).comp z (fixFirst a z)
  have hc (c : ℂ) (w : V) : L (c • w) = c • L w := by
    change D (0,c • w) (b,0) = c • D (0,w) (b,0)
    rw [symmD (0,c • w) (b,0), symmD (0,w) (b,0)]
    have he : (fun q => fderiv ℝ F q (0,c • w)) =ᶠ[𝓝 (a,z)]
        (fun q => c • fderiv ℝ F q (0,w)) := by
      filter_upwards [hol] with q hq
      exact fiberScalar F q hq c w
    let M : V →L[ℝ] V := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
    have hm : HasFDerivAt (fun q => c • fderiv ℝ F q (0,w))
        (M.comp ((ev (0,w)).comp D)) (a,z) :=
      M.hasFDerivAt.comp (a,z) (de (0,w))
    have eqD := (de (0,c • w)).unique (hm.congr_of_eventuallyEq he)
    exact congrArg (fun T : (B × V) →L[ℝ] V => T (b,0)) eqD
  let LC : V →L[ℂ] V :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := hc
      cont := L.continuous }
  -- The real and complex derivatives have identical remainder estimates.
  refine ⟨LC, ?_⟩
  rw [hasFDerivAt_iff_isLittleO] at hr ⊢
  exact hr

end MixedDerivatives

section FiberGeometry

variable (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]

/-- A holomorphic coordinate and its inverse with their underlying real
smooth maps. The coefficient tests range over all such coordinates. -/
structure FiberCoordinate where
  map : OpenPartialHomeomorph Y V
  holomorphic : ∀ y ∈ map.source, MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) map y
  inverse_holomorphic : ∀ z ∈ map.target,
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) map.symm z
  smooth : ∀ y ∈ map.source, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ map y
  inverse_smooth : ∀ z ∈ map.target,
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ map.symm z

variable {V Y}

/-- In holomorphic coordinates the real tangent representative of a
(1,0) field has its complex coefficient in V. This is the scalar
restriction convention of mfderiv_real_of_holomorphic in PaperGeometry. -/
def fieldIn (e : FiberCoordinate V Y) (u : Y → V) (z : V) : V :=
  mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) e.map (e.map.symm z) (u (e.map.symm z))

/-- The coordinate criterion for a holomorphic tangent section. -/
def HolomorphicField (u : Y → V) : Prop :=
  ∀ (e : FiberCoordinate V Y) (z : V), z ∈ e.map.target →
    DifferentiableAt ℂ (fieldIn e u) z

/-- Pull the real metric back to a coordinate domain. -/
def metricIn (e : FiberCoordinate V Y) (g : Y → V →L[ℝ] V →L[ℝ] ℝ)
    (u v z : V) : ℝ :=
  let d : V →L[ℝ] V := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) e.map.symm z
  g (e.map.symm z) (d u) (d v)

variable (V Y)

/-- A smooth Hermitian metric with closed fundamental form. Closedness
is expressed by the cyclic coordinate formula for dω on real vectors. -/
structure KahlerMetric where
  tensor : Y → V →L[ℝ] V →L[ℝ] ℝ
  symmetric : ∀ (y : Y) (u v : V), tensor y u v = tensor y v u
  positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < tensor y u u
  hermitian : ∀ (y : Y) (u v : V),
    tensor y (Complex.I • u) (Complex.I • v) = tensor y u v
  smooth : ∀ (e : FiberCoordinate V Y) (u v : V),
    ContDiffOn ℝ ∞ (metricIn e tensor u v) e.map.target
  closed : ∀ (e : FiberCoordinate V Y) (z : V), z ∈ e.map.target →
    ∀ u v w : V,
      fderiv ℝ (metricIn e tensor (Complex.I • v) w) z u +
      fderiv ℝ (metricIn e tensor (Complex.I • w) u) z v +
      fderiv ℝ (metricIn e tensor (Complex.I • u) v) z w = 0

variable {V Y}

/-- The coordinate formula for the vanishing Lie derivative of the
Riemannian metric along the real field u + conjugate u. -/
def KillingField (m : KahlerMetric V Y) (u : Y → V) : Prop :=
  ∀ (e : FiberCoordinate V Y) (z : V), z ∈ e.map.target →
    ∀ p q : V,
      let X := fieldIn e u
      let g := metricIn e m.tensor
      fderiv ℝ (g p q) z (X z) + g (fderiv ℝ X z p) q z +
        g p (fderiv ℝ X z q) z = 0

/-- A real subspace of aut(Y,ω). The directness condition expresses
that a member of k whose multiple by i also belongs to k vanishes. -/
structure Symmetries (m : KahlerMetric V Y) where
  space : Submodule ℝ (Y → V)
  holomorphic : ∀ u : space, HolomorphicField u.val
  killing : ∀ u : space, KillingField m u.val
  direct : ∀ u : space, Complex.I • u.val ∈ space → u = 0

variable [IsScalarTower ℝ ℂ V] {m : KahlerMetric V Y}

/-- PaperGeometry.ChernConnection defines ComplexSpan as the range of
its real-linear sumMap on k × k. -/
def Symmetries.complexification (K : Symmetries m) : Submodule ℝ (Y → V) :=
  ComplexSpan K.space

/-- The imported splitting uses injectivity of sumMap under precisely
the directness condition of Definition 4.11. -/
def Symmetries.sumEquiv (K : Symmetries m) :
    (K.space × K.space) ≃ₗ[ℝ] K.complexification :=
  split K.space K.direct

/-- The underlying field of the imported equivalence is p + i q. -/
theorem Symmetries.sumEquiv_apply (K : Symmetries m) (a : K.space × K.space) :
    (K.sumEquiv a).val = a.1.val + Complex.I • a.2.val := by
  rcases a with ⟨p,q⟩
  rfl

/-- Membership in k^ℂ is exactly unique representability as p + i q
with both real components in k. -/
theorem Symmetries.mem_complexification_iff (K : Symmetries m) (u : Y → V) :
    u ∈ K.complexification ↔
      ∃! a : K.space × K.space, a.1.val + Complex.I • a.2.val = u := by
  constructor
  · intro hu
    obtain ⟨a, ha⟩ := K.sumEquiv.surjective (⟨u,hu⟩ : K.complexification)
    refine ⟨a, ?_, ?_⟩
    · exact (K.sumEquiv_apply a).symm.trans
        (congrArg (fun w : K.complexification => w.val) ha)
    · intro b hb
      apply K.sumEquiv.injective
      rw [ha]
      apply Subtype.ext
      exact (K.sumEquiv_apply b).trans hb
  · rintro ⟨a, ha, _⟩
    have he : (K.sumEquiv a).val = u := (K.sumEquiv_apply a).trans ha
    rw [← he]
    exact (K.sumEquiv a).property

/-- The real direct sum is closed under the ambient complex scalar action.
The imported rotation sends the two real components (p,q) to (-q,p). -/
theorem Symmetries.complex_smul_mem (K : Symmetries m)
    {u : Y → V} (hu : u ∈ K.complexification) (c : ℂ) :
    c • u ∈ K.complexification := by
  have hi : Complex.I • u ∈ K.complexification := by
    let z : ComplexSpan K.space := ⟨u,hu⟩
    have hr : (rotate K.direct z).val ∈ K.complexification :=
      (rotate K.direct z).property
    rw [rotate_val] at hr
    exact hr
  have hs : c • u = c.re • u + c.im • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
    exact congrArg₂ HAdd.hAdd (IsScalarTower.algebraMap_smul ℂ c.re u)
      (IsScalarTower.algebraMap_smul ℂ c.im (Complex.I • u))
  rw [hs]
  exact K.complexification.add_mem (K.complexification.smul_mem c.re hu)
    (K.complexification.smul_mem c.im hi)

end FiberGeometry

section LogarithmicDerivative

variable {S B Y V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- Holomorphicity of the right logarithmic derivative follows from
joint real smoothness and fiberwise holomorphicity. This result is
independent of the choice of the subspace k. -/
private theorem familyLogHolomorphic (g : S → Y ≃ Y) (s : S)
    (smooth : ∀ y : Y,
      ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
        (fun p : S × Y => g p.1 p.2) (s,y))
    (hol : ∀ᶠ t in 𝓝 s, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g t))
    (inverseHol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g s).symm)
    (inverseSmooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (g s).symm) (b : B) :
    HolomorphicField (manifoldFiberRightLogDerivative (V := V) g s b) := by
  intro e z hz
  let i : V → Y := fun w => (g s).symm (e.map.symm w)
  have center (w : V) : g s (i w) = e.map.symm w := (g s).apply_symm_apply _
  have src (w : V) (hw : w ∈ e.map.target) : g s (i w) ∈ e.map.source := by
    rw [center]
    exact e.map.map_target hw
  have ci (w : V) (hw : w ∈ e.map.target) :
      MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) i w :=
    (inverseHol (e.map.symm w)).comp w (e.inverse_holomorphic w hw)
  have si (w : V) (hw : w ∈ e.map.target) :
      ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ i w :=
    (inverseSmooth (e.map.symm w)).comp w (e.inverse_smooth w hw)
  let H : S × V → V := fun p => e.map (g p.1 (i p.2))
  have smH (w : V) (hw : w ∈ e.map.target) :
      ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ H (s,w) := by
    have pf : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,B) ∞
        (fun p : S × V => p.1) (s,w) := contMDiff_fst _
    have ps : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
        (fun p : S × V => p.2) (s,w) := contMDiff_snd _
    have his : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
        (i ∘ (fun p : S × V => p.2)) (s,w) := by
      refine ContMDiffAt.comp (s,w) ?_ ps
      exact si w hw
    have hp : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V))
        (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) ∞
        (fun p : S × V => (p.1,i p.2)) (s,w) :=
      pf.prodMk his
    exact (e.smooth _ (src w hw)).comp (s,w) ((smooth (i w)).comp (s,w) hp)
  let a : B := chartAt B s s
  let r : B → S := (chartAt B s).symm
  let F : B × V → V := fun q => H (r q.1,q.2)
  have smF (w : V) (hw : w ∈ e.map.target) : ContDiffAt ℝ ∞ F (a,w) := by
    have h : ContDiffWithinAt ℝ ∞ F (Set.range (id : B × V → B × V)) (a,w) :=
      (contMDiffAt_iff.mp (smH w hw)).2
    exact h.contDiffAt (by simp)
  have hr : ContinuousAt r a :=
    (chartAt B s).continuousOn_symm.continuousAt
      ((chartAt B s).open_target.mem_nhds
        ((chartAt B s).map_source (mem_chart_source B s)))
  have hra : r a = s := (chartAt B s).left_inv (mem_chart_source B s)
  have pf : ContinuousAt (fun q : B × V => q.1) (a,z) := continuousAt_fst
  have ps : ContinuousAt (fun q : B × V => q.2) (a,z) := continuousAt_snd
  have rt : ContinuousAt (r ∘ (fun q : B × V => q.1)) (a,z) := by
    refine ContinuousAt.comp ?_ pf
    exact hr
  have it : ContinuousAt (i ∘ (fun q : B × V => q.2)) (a,z) := by
    refine ContinuousAt.comp ?_ ps
    exact (ci z hz).continuousAt
  have gc : ContinuousAt (fun p : S × Y => g p.1 p.2) (r a,i z) := by
    rw [hra]
    exact (smooth (i z)).continuousAt
  have gc' : ContinuousAt
      ((fun p : S × Y => g p.1 p.2) ∘ (fun q : B × V => (r q.1,i q.2))) (a,z) := by
    refine ContinuousAt.comp ?_ (rt.prodMk it)
    exact gc
  have hs0 : g (r a) (i z) ∈ e.map.source := by
    rw [hra]
    exact src z hz
  have hs : ∀ᶠ q : B × V in 𝓝 (a,z), g (r q.1) (i q.2) ∈ e.map.source :=
    gc' (e.map.open_source.mem_nhds hs0)
  have ht : ∀ᶠ q : B × V in 𝓝 (a,z), q.2 ∈ e.map.target :=
    ps (e.map.open_target.mem_nhds hz)
  have hh : ∀ᶠ t in 𝓝 (r a), MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g t) := by
    rw [hra]
    exact hol
  have hh' : ∀ᶠ q : B × V in 𝓝 (a,z),
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (g (r q.1)) := rt hh
  have slices : ∀ᶠ q : B × V in 𝓝 (a,z),
      DifferentiableAt ℂ (fun w => F (q.1,w)) q.2 := by
    filter_upwards [hs,ht,hh'] with q hq hw hg
    have d : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V)
        (fun w : V => F (q.1,w)) q.2 :=
      (e.holomorphic _ hq).comp q.2 ((hg (i q.2)).comp q.2 (ci q.2 hw))
    exact (d.hasMFDerivAt.2.hasFDerivAt (by simp)).differentiableAt
  apply (parameterDerivativeHolomorphic F a b z (smF z hz) slices).congr_of_eventuallyEq
  filter_upwards [e.map.open_target.mem_nhds hz] with w hw
  let k : S → Y := fun t => g t (i w)
  have pair : ContMDiffAt 𝓘(ℝ,B) (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) ∞
      (fun t : S => (t,i w)) s := contMDiffAt_id.prodMk contMDiffAt_const
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V) k s :=
    ((smooth (i w)).comp s pair).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.map (k s) :=
    (e.smooth _ (src w hw)).mdifferentiableAt (by simp)
  have d1 : HasFDerivAt (fun t : B => F (t,w))
      (show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) ((e.map : Y → V) ∘ k) s) a :=
    (he.comp s hk).hasMFDerivAt.2.hasFDerivAt (by simp)
  have d2 := ((smF w hw).differentiableAt (by simp)).hasFDerivAt.comp a
    (fixSecond a w)
  have eqD := d1.unique d2
  rw [mfderiv_comp s he hk] at eqD
  have eqb := congrArg (fun L : B →L[ℝ] V => L b) eqD
  change (show V →L[ℝ] V from mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) e.map (k s))
      ((show B →L[ℝ] V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,V) k s) b) =
    fderiv ℝ F (a,w) (b,0) at eqb
  rw [show k s = e.map.symm w from center w] at eqb
  exact eqb

end LogarithmicDerivative

section Pushforward

variable {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace Y] [ChartedSpace V Y]

private theorem inversePush (g : Y ≃ Y)
    (hg : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) g)
    (hi : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) g.symm) (u : Y → V) :
    manifoldFiberPushforward g.symm (manifoldFiberPushforward g u) = u := by
  funext y
  have e : ((g.symm : Y → Y) ∘ (g : Y → Y)) =ᶠ[𝓝 y] id :=
    Filter.Eventually.of_forall (fun w => g.symm_apply_apply w)
  have h := e.mfderiv_eq (I := 𝓘(ℂ,V)) (I' := 𝓘(ℂ,V))
  rw [mfderiv_comp y (hi (g y)) (hg y), mfderiv_id] at h
  change (show V →L[ℂ] V from mfderiv 𝓘(ℂ,V) 𝓘(ℂ,V) g.symm (g y))
      (manifoldFiberPushforward (V := V) g u (g y)) = u y
  rw [manifoldFiberPushforward_apply_image (V := V) g u y]
  exact congrArg (fun L : V →L[ℂ] V => L (u y)) h

variable [NormedSpace ℝ V]

/-- The two directional inclusions used by CompatibleManifoldChange are
exactly equality of the pushforward image of the real subspace with itself. -/
theorem pushforward_eq_iff (K : Submodule ℝ (Y → V)) (g : Y ≃ Y)
    (hg : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) g)
    (hi : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) g.symm) :
    Set.image (manifoldFiberPushforward g) (K : Set (Y → V)) =
        (K : Set (Y → V)) ↔
      (∀ u : K, manifoldFiberPushforward g u.val ∈ K) ∧
      (∀ u : K, manifoldFiberPushforward g.symm u.val ∈ K) := by
  constructor
  · intro h
    constructor
    · intro u
      have hu : manifoldFiberPushforward g u.val ∈
          Set.image (manifoldFiberPushforward g) (K : Set (Y → V)) :=
        ⟨u.val,u.property,rfl⟩
      rw [h] at hu
      exact hu
    · intro u
      have hu : u.val ∈ Set.image (manifoldFiberPushforward g)
          (K : Set (Y → V)) := by
        rw [h]
        exact u.property
      obtain ⟨v,hv,he⟩ := hu
      rw [← he,inversePush g hg hi]
      exact hv
  · rintro ⟨hp,hm⟩
    apply Set.ext
    intro v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hp ⟨u,hu⟩
    · intro hv
      exact ⟨manifoldFiberPushforward g.symm v,hm ⟨v,hv⟩,
        inversePush g.symm hi hg v⟩

end Pushforward

section Frames

variable {X S E B Y V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] {f : X → S}

variable (A C : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f)

private theorem inverseBase {s : S} (hc : s ∈ C.base) (y : Y) :
    f (C.map.symm (s,y)) = s := by
  have ht := (C.target_iff (s,y)).2 hc
  have h := C.over _ (C.map.map_target ht)
  rw [C.map.right_inv ht] at h
  exact h.symm

private theorem overlapSource {s : S} (ha : s ∈ A.base) (hc : s ∈ C.base) (y : Y) :
    C.map.symm (s,y) ∈ A.map.source := by
  apply (A.source_iff _).2
  rw [inverseBase C hc y]
  exact ha

/-- The fiber component of Φ_a composed with Φ_b inverse. -/
def rawChange (s : S) (y : Y) : Y := (A.map (C.map.symm (s,y))).2

private theorem rawCancel {s : S} (ha : s ∈ A.base) (hc : s ∈ C.base) (y : Y) :
    rawChange C A s (rawChange A C s y) = y := by
  have hx := overlapSource A C ha hc y
  have he : A.map (C.map.symm (s,y)) = (s,rawChange A C s y) :=
    Prod.ext ((A.over _ hx).trans (inverseBase C hc y)) rfl
  change (C.map (A.map.symm (s,rawChange A C s y))).2 = y
  rw [← he,A.map.left_inv hx,C.map.right_inv ((C.target_iff (s,y)).2 hc)]

/-- Extending by the identity outside the overlap permits use of the
project's family derivative. Only the germ inside the overlap enters. -/
def transition (s : S) : Y ≃ Y := by
  classical
  exact if h : s ∈ A.base ∩ C.base then
    { toFun := rawChange A C s
      invFun := rawChange C A s
      left_inv := rawCancel A C h.1 h.2
      right_inv := rawCancel C A h.2 h.1 }
  else Equiv.refl Y

theorem transition_apply {s : S} (ha : s ∈ A.base) (hc : s ∈ C.base) (y : Y) :
    transition A C s y = rawChange A C s y := by
  classical
  have h : s ∈ A.base ∩ C.base := ⟨ha,hc⟩
  unfold transition
  conv_lhs => rw [dite_eq_left h]
  rfl

theorem transition_symm {s : S} (ha : s ∈ A.base) (hc : s ∈ C.base) :
    (transition A C s).symm = transition C A s := by
  classical
  have h : s ∈ A.base ∩ C.base := ⟨ha,hc⟩
  have h' : s ∈ C.base ∩ A.base := ⟨hc,ha⟩
  unfold transition
  conv_lhs => rw [dite_eq_left h]
  conv_rhs => rw [dite_eq_left h']
  rfl

theorem transition_agrees (x : X) (ha : x ∈ A.map.source) (hc : x ∈ C.map.source) :
    (A.map x).2 = transition A C (f x) (C.map x).2 := by
  rw [transition_apply A C ((A.source_iff x).1 ha) ((C.source_iff x).1 hc)]
  have he : (f x,(C.map x).2) = C.map x := Prod.ext (C.over x hc).symm rfl
  change (A.map x).2 = (A.map (C.map.symm (f x,(C.map x).2))).2
  rw [he,C.map.left_inv hc]

/-- Joint smoothness follows from the two frame maps on their open domains. -/
theorem transition_smooth {s : S} (ha : s ∈ A.base) (hc : s ∈ C.base) (y : Y) :
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun p : S × Y => transition A C p.1 p.2) (s,y) := by
  have ht := (C.target_iff (s,y)).2 hc
  have hC := C.inverse_smooth.contMDiffAt (C.map.open_target.mem_nhds ht)
  have hA := A.smooth.contMDiffAt
    (A.map.open_source.mem_nhds (overlapSource A C ha hc y))
  have hp : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun p : S × Y => p.2) (A.map (C.map.symm (s,y))) := contMDiff_snd _
  have h : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun p : S × Y => (A.map (C.map.symm p)).2) (s,y) :=
    hp.comp (s,y) (hA.comp (s,y) hC)
  apply h.congr_of_eventuallyEq
  filter_upwards [A.map.open_target.mem_nhds ((A.target_iff (s,y)).2 ha),
    C.map.open_target.mem_nhds ht] with p hpa hpc
  exact transition_apply A C ((A.target_iff p).1 hpa) ((C.target_iff p).1 hpc) p.2

/-- The curve formula in Definition 4.11 holds with the inverse fixed at
γ(0). The velocity of γ is its real differential applied to 1. -/
theorem rightLog_along_curve (γ : ℝ → S)
    (ha : γ 0 ∈ A.base) (hc : γ 0 ∈ C.base)
    (hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ 0) (z : Y) :
    (show ℝ →L[ℝ] V from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V)
      (fun t => transition A C (γ t) ((transition A C (γ 0)).symm z)) 0) 1 =
    manifoldFiberRightLogDerivative (V := V) (transition A C) (γ 0)
      ((show ℝ →L[ℝ] B from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ 0) 1) z := by
  let y := (transition A C (γ 0)).symm z
  have hp : ContMDiffAt 𝓘(ℝ,B) (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) ∞
      (fun t : S => (t,y)) (γ 0) := contMDiffAt_id.prodMk contMDiffAt_const
  have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V)
      (fun t : S => transition A C t y) (γ 0) :=
    ((transition_smooth A C ha hc y).comp (γ 0) hp).mdifferentiableAt (by simp)
  exact congrArg (fun L : ℝ →L[ℝ] V => L 1) (mfderiv_comp 0 hd hγ)

variable [NormedSpace ℂ V]

/-- The two conditions on every point and real tangent direction of a
single ordered chart overlap. The pushforward condition is image equality. -/
def CompatibleOn (K : Submodule ℝ (Y → V)) : Prop :=
  ∀ s ∈ A.base ∩ C.base,
    Set.image (manifoldFiberPushforward (transition A C s)) (K : Set (Y → V)) =
      (K : Set (Y → V)) ∧
    ∀ v : TangentSpace 𝓘(ℝ,B) s,
      manifoldFiberRightLogDerivative (B := B) (V := V) (transition A C) s v ∈ K

end Frames

section Atlases

open TopologicalSpace

variable {X S E B Y V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- A common collection of unitary full-fiber trivializations of a smooth
surjective bundle. Its fiber coordinate changes are holomorphic isometries.
The reverse ordered pair supplies each holomorphic inverse. An atlas below
selects a covering family, thereby specifying the fiberwise complex
structure and its Kähler metric in the unitary trivializations. -/
structure UnitaryCharts (f : X → S) (m : KahlerMetric V Y)
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [T2Space X] [SecondCountableTopology X]
    [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
    [IsManifold 𝓘(ℂ,V) ∞ Y] where
  projection : NzLean.RelativelyKahlerFibrations.Definition41.IsSmoothBundleProjection
    (E := E) (B := B) (V := V) (Y := Y) f
  frames : Set (FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f)
  open_base : ∀ A : frames, IsOpen A.val.base
  holomorphic : ∀ A C : frames, ∀ s ∈ A.val.base ∩ C.val.base,
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (transition A.val C.val s)
  isometry : ∀ A C : frames, ∀ s ∈ A.val.base ∩ C.val.base,
    ∀ (y : Y) (u v : V),
      let g := transition A.val C.val s
      let d : V →L[ℝ] V := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) g y
      m.tensor (g y) (d u) (d v) = m.tensor y u v

variable [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] {f : X → S} {m : KahlerMetric V Y}

/-- In particular, every base point has a point of the total space above
it, as required by the underlying smooth fiber bundle in Definition 4.1. -/
theorem UnitaryCharts.projection_surjective
    (P : UnitaryCharts (E := E) (B := B) f m) : Function.Surjective f := by
  have h := P.projection
  unfold NzLean.RelativelyKahlerFibrations.Definition41.IsSmoothBundleProjection at h
  exact h.2.2.2.1

variable (P : UnitaryCharts (E := E) (B := B) f m) (A C : P.frames)

private theorem inverseHolomorphic {s : S} (hs : s ∈ A.val.base ∩ C.val.base) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (transition A.val C.val s).symm := by
  rw [transition_symm A.val C.val hs.1 hs.2]
  exact P.holomorphic C A s ⟨hs.2,hs.1⟩

/-- Every unitary transition has holomorphic logarithmic derivative,
including before a real subspace of infinitesimal symmetries is chosen. -/
theorem rightLog_holomorphic {s : S} (hs : s ∈ A.val.base ∩ C.val.base)
    (v : TangentSpace 𝓘(ℝ,B) s) :
    HolomorphicField (manifoldFiberRightLogDerivative (B := B) (V := V)
      (transition A.val C.val) s v) := by
  have hh : ∀ᶠ t in 𝓝 s,
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (transition A.val C.val t) := by
    filter_upwards [(P.open_base A).mem_nhds hs.1,
      (P.open_base C).mem_nhds hs.2] with t ha hc
    exact P.holomorphic A C t ⟨ha,hc⟩
  have hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (transition A.val C.val s).symm := by
    rw [transition_symm A.val C.val hs.1 hs.2]
    intro y
    have hp : ContMDiffAt 𝓘(ℝ,V) (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)) ∞
        (fun w : Y => (s,w)) y := contMDiffAt_const.prodMk contMDiffAt_id
    exact (transition_smooth C.val A.val hs.2 hs.1 y).comp y hp
  exact familyLogHolomorphic (transition A.val C.val) s
    (transition_smooth A.val C.val hs.1 hs.2) hh (inverseHolomorphic P A C hs) hi v

/-- On a unitary overlap, the image equality in Definition 4.11 is
precisely preservation by the two ordered changes of frame. -/
theorem transition_pushforward_eq_iff (K : Submodule ℝ (Y → V))
    {s : S} (hs : s ∈ A.val.base ∩ C.val.base) :
    Set.image (manifoldFiberPushforward (transition A.val C.val s))
        (K : Set (Y → V)) = (K : Set (Y → V)) ↔
      (∀ u : K, manifoldFiberPushforward (transition A.val C.val s) u.val ∈ K) ∧
      (∀ u : K, manifoldFiberPushforward (transition C.val A.val s) u.val ∈ K) := by
  have h := pushforward_eq_iff K (transition A.val C.val s)
    (P.holomorphic A C s hs) (inverseHolomorphic P A C hs)
  rw [transition_symm A.val C.val hs.1 hs.2] at h
  exact h

/-- Conversion to the existing gluing record uses the actual change of
frame and the forward implication of the image-equality criterion. -/
def asCompatibleManifoldChange (K : Symmetries m)
    (h : CompatibleOn A.val C.val K.space) {s : S}
    (hs : s ∈ A.val.base ∩ C.val.base) :
    CompatibleManifoldChange K.space A.val C.val s where
  fiber := transition A.val C.val
  agrees := transition_agrees A.val C.val
  holomorphic := P.holomorphic A C s hs
  push_mem := ((transition_pushforward_eq_iff P A C K.space hs).mp (h s hs).1).1
  log_mem := (h s hs).2

/-- An indexed unitary atlas covers the original base by its open sets. -/
structure UnitaryAtlas (P : UnitaryCharts (E := E) (B := B) f m) (ι : Type*) where
  frame : ι → P.frames
  covers : ∀ s : S, ∃ i : ι, s ∈ (frame i).val.base

variable {P : UnitaryCharts (E := E) (B := B) f m} {ι κ : Type*}

/-- Definition 4.11 requires both conditions on every ordered overlap
within the unitary atlas. -/
def KCompatible (K : Symmetries m) (U : UnitaryAtlas P ι) : Prop :=
  ∀ i j : ι, CompatibleOn (U.frame i).val (U.frame j).val K.space

/-- Definition 4.11, equivalence of two k-compatible unitary atlases.
The indexing types may differ. Every mixed overlap is tested in both
orders with the same pushforward equality and right logarithmic derivative
condition as the overlaps within each atlas. -/
def EquivalentKCompatibleAtlases (K : Symmetries m)
    (U : {u : UnitaryAtlas P ι // KCompatible K u})
    (W : {w : UnitaryAtlas P κ // KCompatible K w}) : Prop :=
  ∀ (i : ι) (j : κ),
    CompatibleOn (U.val.frame i).val (W.val.frame j).val K.space ∧
    CompatibleOn (W.val.frame j).val (U.val.frame i).val K.space

end Atlases

end NzLean.RelativelyKahlerFibrations.Definition411

end
