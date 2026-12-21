import NonlinearBKNMorphism.Geometry.Correspondence.ConjugateJet
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothBundle
import NonlinearBKNMorphism.Geometry.Vertical.CompareFiber
import NonlinearBKNMorphism.Geometry.Vertical.KahlerChern

/-!
# Isotropy and adjoints with the metric's own Chern derivative

The endomorphism at a zero only depends on the restriction to the fiber.
We use the actual vertical Chern operator and allow all extensions of the
given fiber field that are smooth at the point.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization
namespace NonlinearBKNMorphism.HarmonicMetric

universe u v w z
open scoped InnerProduct
open Linearization.Curved
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Bochner

set_option maxHeartbeats 1500000

variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}
  {A : AlmostConnection P} {D : QuotientDbar P}
  {θ : AlmostHiggsField P} {K : RealConnection B E P.f}

local instance chernJetComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance chernJetDim : FiniteDimensional ℂ E :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ E

open Vertical.Native
open NzLean.ComplexGeometry.AssociatedBundle
open VectorField Coupling.Global
local instance chernJetBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)
  {x : X} (Z : (y : X) → P.T10 y)

/-- A complex endomorphism determined by Chern differentiation of a field
along the given fiber. Existence of an extension is part of the assertion. -/
structure IsChernJet (x : X) (Z : (y : X) → P.T10 y) (T : Module.End ℂ (P.T10 x)) : Prop where
  extension_exists : ∃ U : (y : X) → P.T10 y,
    SmoothComplexAt B E (fun y => (U y).val) x ∧ ∀ y, P.f y = P.f x → U y = Z y
  derivative : ∀ U : (y : X) → P.T10 y,
    SmoothComplexAt B E (fun y => (U y).val) x → (∀ y, P.f y = P.f x → U y = Z y) →
    ∀ a : P.T10 x, FiberChern.derivative (T := B × E) g H id U x (vr a.val) = T a

theorem IsChernJet.unique {T T' : Module.End ℂ (P.T10 x)}
    (h : IsChernJet g H x Z T) (h' : IsChernJet g H x Z T') : T = T' := by
  obtain ⟨U,hU,he⟩ := h.extension_exists
  exact LinearMap.ext fun a => (h.derivative U hU he a).symm.trans (h'.derivative U hU he a)

variable (C : ProductChart P E) (hx : x ∈ C.c.source)

include hx in
/-- At a zero the symbol part of the metric connection vanishes. -/
theorem chern_at_zero (hZ : SmoothComplexAt B E (fun y => (Z y).val) x)
    (hz : Z x = 0) (v : P.T10 x) :
    C.frame hx (FiberChern.derivative (T := B × E) g H id Z x (vr v.val)) =
      fderiv ℝ (C.components Z) (C.c x) (0,C.frame hx v) := by
  let L := FiberChern.connection g
  let A := RealConnection.quotientPartial P H
  let D := RealConnection.quotientDbar P H
  let c := L.chart x
  have hc := L.mem x
  let b : B × E := vr v.val
  have da := component_deriv C Z hx hZ
  have hh := (derivative_change C c id Z (s := x) hx hc mdifferentiableAt_id da.1).1
  have hd : direction C id x b = (0,C.frame hx v) := by
    have h := (C.push_constant hx (C.frame hx v)).1
    rw [C.constant_eq hx,LinearEquiv.symm_apply_apply] at h
    exact h
  have he : C.frame hx (L.covariant A D id Z x b) =
      localDerivative C A D id Z (FiberChern.symbol C g) x b := by
    have hg := localDerivative_change c C A D id Z (s := x) hc hx mdifferentiableAt_id hh
      (FiberChern.symbol_change c C g hc hx) b
    rw [c.frame_change C hc hx]
    unfold Vertical.Native.FiberConnection.covariant
    unfold c
    simp only [id_eq,LinearEquiv.apply_symm_apply]
    exact hg.symm
  refine he.trans ?_
  change mder (components C id Z) x b + matrix C A D (FiberChern.symbol C g) x
    (direction C id x b) (C.frame hx (Z x)) = _
  rw [da.2,hd,hz,map_zero,vertical_matrix C A D hx,map_zero,add_zero]

include hx in
theorem chern_jet_of_coordinates (W : E → E)
    (hd : DifferentiableAt ℂ W (C.c x).2) (hz : W (C.c x).2 = 0)
    (h : (fun z => C.components Z ((C.c x).1,z)) =ᶠ[𝓝 (C.c x).2] W)
    (he : ∃ U : (y : X) → P.T10 y,
      SmoothComplexAt B E (fun y => (U y).val) x ∧ ∀ y, P.f y = P.f x → U y = Z y) :
    IsChernJet g H x Z ((C.frame hx).symm.toLinearMap.comp
      ((fderiv ℂ W (C.c x).2).toLinearMap.comp (C.frame hx).toLinearMap)) := by
  refine ⟨he,fun U hU hUZ v => ?_⟩
  have e : (fun z => C.components U ((C.c x).1,z)) =ᶠ[𝓝 (C.c x).2] W := by
    have ht : ContinuousAt (fun z : E => ((C.c x).1,z)) (C.c x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (C.c.open_target.mem_nhds (C.c.map_source hx)), h]
      with z hz' ez
    have hp : P.f (C.c.symm ((C.c x).1,z)) = P.f x := by
      rw [C.projection hz']
      change C.d.symm (C.c x).1 = P.f x
      rw [(C.over x hx).2,C.d.left_inv (C.over x hx).1]
    refine Eq.trans ?_ ez
    unfold ProductChart.components
    rw [hUZ _ hp]
  have zU : U x = 0 := by
    apply (C.frame hx).injective
    rw [map_zero,← C.components_frame U hx]
    exact e.eq_of_nhds.trans hz
  have j := (hasFDerivAt_const (𝕜 := ℝ) (C.c x).1 (C.c x).2).prodMk
    (hasFDerivAt_id (C.c x).2)
  have d := (C.components_smooth U hx hU).differentiableAt (by simp)
  have df := compAtImage d j rfl
  apply (C.frame hx).injective
  rw [chern_at_zero g H U C hx hU zU]
  change _ = C.frame hx ((C.frame hx).symm (fderiv ℂ W (C.c x).2 (C.frame hx v)))
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun
    (df.fderiv.symm.trans (e.fderiv_eq.trans (hd.fderiv_restrictScalars ℝ))) (C.frame hx v)

variable (hZ : SmoothComplexAt B E (fun y => (Z y).val) x)
  (hhol : P.FiberwiseHolomorphicAt Z x) (hz : Z x = 0)
  (hk : FiberKilling g (P.f x) (fun y => Z y.val))

include hx hZ hhol in
private theorem hol_at_zero :
    RelativeAt (C.components Z) (C.c x) := by
  apply C.relative_of_bracket hx ((C.components_smooth Z hx hZ).differentiableAt (by simp)) _ hhol
  filter_upwards [C.c.open_source.mem_nhds hx] with y hy
  exact (C.components_frame Z hy).symm

include hx hZ hhol hz hk in
private theorem skew_real (T : Module.End ℂ (P.T10 x))
    (hT : ∀ v, C.frame hx (T v) = verticalD (C.components Z) (C.c x) (C.frame hx v))
    (a b : P.T10 x) :
    (fiberPair g x (T a) b).re + (fiberPair g x a (T b)).re = 0 := by
  let W := fun z => C.components Z ((C.c x).1,z)
  have zW : W (C.c x).2 = 0 := by
    change C.components Z (C.c x) = 0
    rw [C.components_frame Z hx,hz,map_zero]
  have d : DifferentiableAt ℂ W (C.c x).2 := (hol_at_zero Z C hx hZ hhol).fiber
  have k := fiber_killing_coordinates g Z C hx hk (C.frame hx a) (C.frame hx b)
  have e (v : E) : lieBracket ℝ W (fun _ => v) (C.c x).2 =
      -verticalD (C.components Z) (C.c x) v := by
    rw [lieBracket, zW, map_zero, zero_sub, d.fderiv_restrictScalars ℝ]
    rfl
  change metricLie _ W _ _ _ = 0 at k
  unfold metricLie at k
  rw [zW, map_zero, e, e, ← hT,
    ← hT] at k
  rw [fiberPair_re, fiberPair_re, ← MetricChart.pairing_frame C g hx,
    ← MetricChart.pairing_frame C g hx]
  simp only [MetricChart.pairing, map_neg, LinearMap.neg_apply, smul_neg, sub_neg_eq_add,
    zero_add] at k ⊢
  exact k

include hx hZ hhol hz hk in
/-- Lemma 4.26 with the Chern derivative determined by the metric itself. -/
theorem chern_isotropy :
    ∃ T : Module.End ℂ (P.T10 x), IsChernJet g H x Z T ∧
      (∀ v, C.frame hx (T v) = verticalD (C.components Z) (C.c x) (C.frame hx v)) ∧
      ∀ a b, fiberPair g x (T a) b + fiberPair g x a (T b) = 0 := by
  let T := (C.frame hx).symm.toLinearMap.comp
    ((verticalD (C.components Z) (C.c x)).toLinearMap.comp (C.frame hx).toLinearMap)
  have hT (v : P.T10 x) : C.frame hx (T v) =
      verticalD (C.components Z) (C.c x) (C.frame hx v) := (C.frame hx).apply_symm_apply _
  refine ⟨T,?_,hT,fun a b => ?_⟩
  · exact chern_jet_of_coordinates g H Z C hx _
      (hol_at_zero Z C hx hZ hhol).fiber
      (by change C.components Z (C.c x) = 0; rw [C.components_frame Z hx,hz,map_zero])
      (Filter.EventuallyEq.rfl) ⟨Z,hZ,fun _ _ => rfl⟩
  have h := skew_real g Z C hx hZ hhol hz hk T hT a
  have d := h (Complex.I • b)
  rw [map_smul, fiberPair_smul_I, fiberPair_smul_I] at d
  rw [Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im] at d
  apply Complex.ext
  · exact h b
  · rw [Complex.add_im,Complex.zero_im]
    linarith only [d]

/-- Lemma 4.27 with no separately supplied fiber connection. Both
endomorphisms are characterized by the Chern derivative on every smooth
extension of the prescribed field along the fiber. -/
theorem Centered.chern_section_at
    (r : RealFormData P θ) (hkill : ∀ s, ∀ W ∈ r.k s, FiberKilling g s W)
    (hu : IsHiggsSection P u (RealConnection.quotientDbar P H) θ)
    (hf : IsFlat u (totalConnection P H θ r.conjugate r.smooth)) (s : S) (a : B)
    (C : Centered P u) (hs : s ∈ C.base.source) (herm : C.Unitary g) (b : B)
    (hb : C.product.argument b (P.f (u.map s)) = a) :
    let M := C.data (Centered.kahlerOperators g (RealConnection.quotientPartial P H)
      (RealConnection.quotientDbar P H) θ r.conjugate)
    let e := C.product.frame (C.source s hs)
    let T := e.symm.toLinearMap.comp ((M.higgs b (C.base s)).toLinearMap.comp e.toLinearMap)
    let R := e.symm.toLinearMap.comp ((lin M.U b (C.base s)).toLinearMap.comp e.toLinearMap)
    IsChernJet g H (u.map s) (fun y => θ.field y a) T ∧
      IsChernJet g H (u.map s) (fun y => r.conjugate y (baseBar a)) R ∧
      ∀ v w, fiberPair g (u.map s) (T v) w = fiberPair g (u.map s) v (R w) := by
  let A := RealConnection.quotientPartial P H
  let D := RealConnection.quotientDbar P H
  have hK := totalConnection_spec P H A D θ r.conjugate r.smooth
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H)
  let O := Centered.kahlerOperators g A D θ r.conjugate
  let M := C.data O
  have direction_eq : C.direction (C.base s) b = a := by
    have q := C.argument_eq b (C.target hs)
    rw [C.inverse hs] at q
    exact q.trans hb
  have h₀ : M.KillingAt (C.base s) :=
    C.killing_of_real_form H A D r r.frame_expansion.direct_sections hkill (C.base.map_source hs)
  have z : M.HiggsFlatAt (C.base s) := C.higgsFlat O hs hK hu hf
  obtain ⟨ht,hr⟩ := M.real_decomposition (C.base s) b
  have hadj : lin M.U b (C.base s) = ContinuousLinearMap.adjoint (M.higgs b (C.base s)) := by
    unfold Chart.higgs lin jet
    rw [ht,hr]
    exact conj_adjoint (herm.data A D θ r.conjugate _ (C.base.map_source hs))
      (h₀ b).1 (h₀ _).1 (h₀ b).2 (h₀ _).2 (ht ▸ z.higgs b) (hr ▸ (z.zeros b).2)
  have hc : C.product.c (u.map s) = (C.base s,0) := C.section_coord hs
  have hn : ∀ᶠ w in 𝓝 (0 : E), (C.base s,w) ∈ C.total.target := by
    have d : ContinuousAt (fun w : E => (C.base s,w)) 0 := continuousAt_const.prodMk continuousAt_id
    exact d.eventually (C.total.open_target.eventually_mem (C.target hs))
  let e := C.product.frame (C.source s hs)
  refine ⟨?_, ?_, fun v w => ?_⟩
  · have d : DifferentiableAt ℂ (fiber (M.T b) (C.base s)) 0 := by
      rw [ht]
      exact (h₀ b).1.add ((h₀ _).1.const_smul Complex.I)
    have h : (fun w => C.product.components (fun y => θ.field y a) (C.base s,w)) =ᶠ[𝓝 0]
        fiber (M.T b) (C.base s) := by
      filter_upwards [hn] with w hw
      change _ = (C.data O).T b (C.base s,w)
      rw [C.theta_eq O hw b]
      simp only [direction_eq]
      rfl
    have ex : ∃ U : (y : X) → P.T10 y, SmoothComplexAt B E (fun y => (U y).val) (u.map s) ∧
        ∀ y, P.f y = P.f (u.map s) → U y = θ.field y a := by
      refine ⟨fun y => θ.field y (C.product.argument b (P.f y)),
        θ.smooth _ _ (C.product.argument_smooth (C.source s hs) b), fun y hy => ?_⟩
      simp only [hy,hb]
    have q := chern_jet_of_coordinates g H (fun y => θ.field y a) C.product (C.source s hs)
      (fiber (M.T b) (C.base s)) (by rw [hc]; exact d)
      (by rw [hc]; exact z.higgs b) (by rw [hc]; exact h) ex
    rw [hc] at q
    exact q
  · have d : DifferentiableAt ℂ (fiber (M.U b) (C.base s)) 0 := by
      rw [hr]
      exact (h₀ b).1.neg.add ((h₀ _).1.const_smul Complex.I)
    have h : (fun w => C.product.components (fun y => r.conjugate y (baseBar a)) (C.base s,w))
        =ᶠ[𝓝 0] fiber (M.U b) (C.base s) := by
      filter_upwards [hn] with w hw
      change _ = (C.data O).U b (C.base s,w)
      rw [C.thetaBar_eq O hw b]
      simp only [direction_eq]
      rfl
    have ex : ∃ U : (y : X) → P.T10 y, SmoothComplexAt B E (fun y => (U y).val) (u.map s) ∧
        ∀ y, P.f y = P.f (u.map s) → U y = r.conjugate y (baseBar a) := by
      refine ⟨fun y => r.conjugate y (baseBar (C.argument b y)),
        r.smooth _ _ (C.argument_smooth hs b), fun y hy => ?_⟩
      have e' : C.argument b y = a := by
        unfold Centered.argument
        rw [hy]
        exact hb
      simp only [e']
    have q := chern_jet_of_coordinates g H (fun y => r.conjugate y (baseBar a))
      C.product (C.source s hs) (fiber (M.U b) (C.base s)) (by rw [hc]; exact d)
      (by rw [hc]; exact (z.zeros b).2) (by rw [hc]; exact h) ex
    rw [hc] at q
    exact q
  · rw [herm.pair hs, herm.pair hs]
    change inner ℂ (e (e.symm (M.higgs b (C.base s) (e v)))) (e w) =
      inner ℂ (e v) (e (e.symm (lin M.U b (C.base s) (e w))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hadj]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- Lemma 4.27 with no separately supplied fiber connection. Both
endomorphisms are characterized by the Chern derivative on every smooth
extension of the prescribed field along the fiber. -/
theorem chern_section_adjoint
    (r : RealFormData P θ) (hkill : ∀ s, ∀ W ∈ r.k s, FiberKilling g s W)
    (hu : IsHiggsSection P u (RealConnection.quotientDbar P H) θ)
    (hf : IsFlat u (totalConnection P H θ r.conjugate r.smooth)) (s : S) (a : B) :
    ∃ T R : Module.End ℂ (P.T10 (u.map s)),
      IsChernJet g H (u.map s) (fun y => θ.field y a) T ∧
      IsChernJet g H (u.map s) (fun y => r.conjugate y (baseBar a)) R ∧
      ∀ v w, fiberPair g (u.map s) (T v) w = fiberPair g (u.map s) v (R w) := by
  obtain ⟨F,hF⟩ := exists_unitary_cover u g (fun s => adapted_at P (u.map s))
  obtain ⟨i,hi⟩ := F.cover s
  let C := F.chart i
  have hs : s ∈ C.base.source := hi
  have herm : C.Unitary g := hF i
  let b := C.product.baseFrame (C.product.over _ (C.source s hs)).1 a
  have hb : C.product.argument b (P.f (u.map s)) = a :=
    C.product.argument_center (C.product.over _ (C.source s hs)).1 a
  exact ⟨_,_,Centered.chern_section_at g H r hkill hu hf s a C hs herm b hb⟩

/-- The coefficients of the two Chern endomorphisms in
`Centered.chern_section_at` are smooth. They have type (1,0) and (0,1). -/
theorem Centered.chern_section_forms
    (r : RealFormData P θ) (hkill : ∀ s, ∀ W ∈ r.k s, FiberKilling g s W)
    (C : Centered P u) (s : S) (hs : s ∈ C.base.source) :
    let M := C.data (Centered.kahlerOperators g (RealConnection.quotientPartial P H)
      (RealConnection.quotientDbar P H) θ r.conjugate)
    IsLinearMap ℂ (fun v => M.higgs v (C.base s)) ∧
      (∀ v w, lin M.U (v+w) (C.base s) = lin M.U v (C.base s) + lin M.U w (C.base s)) ∧
      (∀ (z : ℂ) v, lin M.U (z • v) (C.base s) = star z • lin M.U v (C.base s)) ∧
      ∀ v, ContDiffAt ℝ ∞ (fun t => (M.higgs v t).restrictScalars ℝ) (C.base s) ∧
        ContDiffAt ℝ ∞ (fun t => (lin M.U v t).restrictScalars ℝ) (C.base s) := by
  let A := RealConnection.quotientPartial P H
  let D := RealConnection.quotientDbar P H
  let O := Centered.kahlerOperators g A D θ r.conjugate
  let M := C.data O
  have hk : ∀ t ∈ C.base.target, M.KillingAt t :=
    fun _ ht => C.killing_of_real_form H A D r r.frame_expansion.direct_sections hkill ht
  have h (t : B) (ht : t ∈ C.base.target) (v : B) : Regular (M.T v) t ∧ Regular (M.U v) t := by
    have d := C.smooth_fields (C.base.map_target ht) O r.smooth v
    rw [C.base.right_inv ht] at d
    refine ⟨⟨d.1.of_le (by simp),?_⟩,⟨d.2.of_le (by simp),?_⟩⟩
    · filter_upwards [C.base.open_target.eventually_mem ht] with q hq
      rw [(M.real_decomposition q v).1]
      exact (hk q hq v).1.add ((hk q hq _).1.const_smul Complex.I)
    · filter_upwards [C.base.open_target.eventually_mem ht] with q hq
      rw [(M.real_decomposition q v).2]
      exact (hk q hq v).1.neg.add ((hk q hq _).1.const_smul Complex.I)
  have h₀ := h _ (C.base.map_source hs)
  refine ⟨higgs_form M.T _ (fun v => (h₀ v).1),fun v w => ?_,fun z v => ?_,fun v => ?_⟩
  · change lin M.U (v+w) (C.base s) = lin M.U v (C.base s) + lin M.U w (C.base s)
    simp only [lin, map_add, (h₀ v).2.jet_add (h₀ w).2]
  · change lin M.U (z • v) (C.base s) = star z • lin M.U v (C.base s)
    simp only [lin, map_smulₛₗ, starRingEnd_apply, (h₀ v).2.jet_smul]
  · have hn := C.base.open_target.eventually_mem (C.base.map_source hs)
    have d := C.smooth_fields hs O r.smooth v
    exact ⟨jet_smooth (hn.mono fun t ht => (h t ht v).1) d.1,
      jet_smooth (hn.mono fun t ht => (h t ht v).2) d.2⟩

end NonlinearBKNMorphism.HarmonicMetric
