import NonlinearBKNMorphism.Geometry.Correspondence.FiberIsotropy
import NonlinearBKNMorphism.Geometry.Correspondence.DirectImageGenerators

/-!
# Adjointness along a simultaneous Higgs and flat section

Vertical differentiation of the conjugate field is independent of the
extension of the base argument. A unitary chart centered on the section
identifies both covariant derivatives with the jets of their coefficients.
The conclusion is on the original vertical tangent spaces.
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

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.ComplexGeometry.AssociatedBundle
local instance conjugateRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S


namespace FiberConnection

variable (N : FiberConnection P)

/-- Vertical differentiation at a point depends only on the restriction
of a smooth field to the fiber through that point. -/
theorem cov_eq_of_fiber {U U' : (y : X) → P.T10 y}
    (hU : SmoothComplexAt B V (fun y => (U y).val) x)
    (hU' : SmoothComplexAt B V (fun y => (U' y).val) x)
    (h : ∀ y, P.f y = P.f x → U y = U' y) : N.cov x U = N.cov x U' := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨C,hx⟩ := product_at P x
  have ex := h x rfl
  have e : (fun z => C.components U ((C.c x).1,z)) =ᶠ[𝓝 (C.c x).2]
      fun z => C.components U' ((C.c x).1,z) := by
    have ht : ContinuousAt (fun z : V => ((C.c x).1,z)) (C.c x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (C.c.open_target.mem_nhds (C.c.map_source hx))] with z hz
    have hp : P.f (C.c.symm ((C.c x).1,z)) = P.f x := by
      rw [C.projection hz]
      change C.d.symm (C.c x).1 = P.f x
      rw [(C.over x hx).2,C.d.left_inv (C.over x hx).1]
    unfold ProductChart.components
    rw [h _ hp]
  have part (v : V) : fderiv ℝ (C.components U) (C.c x) (0,v) =
      fderiv ℝ (C.components U') (C.c x) (0,v) := by
    have j := (hasFDerivAt_const (𝕜 := ℝ) (C.c x).1 (C.c x).2).prodMk
      (hasFDerivAt_id (C.c x).2)
    have d := (C.components_smooth U hx hU).differentiableAt (by simp)
    have d' := (C.components_smooth U' hx hU').differentiableAt (by simp)
    have df := compAtImage d j rfl
    have df' := compAtImage d' j rfl
    exact DFunLike.congr_fun (df.fderiv.symm.trans (e.fderiv_eq.trans df'.fderiv)) v
  apply LinearMap.ext
  intro v
  have he : v = C.constant (C.frame hx v) x := by
    rw [C.constant_eq hx,LinearEquiv.symm_apply_apply]
  apply (C.frame hx).injective
  rw [he,N.cov_formula C U hx hU,N.cov_formula C U' hx hU',ex]
  unfold ProductChart.partialComponent
  rw [part,part]

variable (φ : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y)

private theorem anti_argument (C : ProductChart P V) (hx : x ∈ C.c.source) (v : B) :
    SmoothBaseAt B V P.f (fun y => (baseBar (C.argument v (P.f y))).val) x := by
  obtain ⟨t,ht,hr,hi⟩ := C.argument_smooth hx v
  refine ⟨t,ht,hr,?_⟩
  change ContMDiffAt _ _ _ (fun y => inChartD ℂ (chartAt B t) (P.f y)
    (-(Complex.I • C.argument v (P.f y)))) _ at hi
  simp only [map_neg] at hi
  change ContMDiffAt _ _ _ (fun y => inChartD ℂ (chartAt B t) (P.f y)
    (Complex.I • C.argument v (P.f y))) _
  simpa only [neg_neg] using hi.neg

/-- The vertical covariant derivative of the conjugate field evaluated
on the conjugate of the base tangent vector. -/
def conjugateJet (x : X) (a : B) : Module.End ℂ (P.T10 x) :=
  let C := (product_at P x).choose
  let h := (product_at P x).choose_spec
  let v := C.baseFrame (C.over _ h).1 a
  N.cov x (fun y => φ y (baseBar (C.argument v (P.f y))))

theorem conjugateJet_eq (hs : SmoothConjugateField P φ) (C : ProductChart P V)
    (hx : x ∈ C.c.source) (a : B) :
    N.conjugateJet φ x (C.argument a (P.f x)) =
      N.cov x (fun y => φ y (baseBar (C.argument a (P.f y)))) := by
  let C' := (product_at P x).choose
  have hx' : x ∈ C'.c.source := (product_at P x).choose_spec
  let b := C'.baseFrame (C'.over _ hx').1 (C.argument a (P.f x))
  apply N.cov_eq_of_fiber (hs _ _ (anti_argument C' hx' b)) (hs _ _ (anti_argument C hx a))
  intro y h
  rw [h]
  exact congrArg (fun v => φ y (baseBar v)) (C'.argument_center (C'.over _ hx').1 _)

end FiberConnection
end NonlinearBKNMorphism.Linearization.Curved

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
  {u : SmoothSection B E P.f} {g : FiberwiseKahlerMetric P}
  {A : AlmostConnection P} {D : QuotientDbar P}
  {θ : AlmostHiggsField P} {K : RealConnection B E P.f}

local instance antiJetComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance antiJetDim : FiniteDimensional ℂ E :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ E

theorem Centered.Unitary.pair {C : Centered P u} (h : C.Unitary g)
    {s : S} (hs : s ∈ C.base.source) (a b : P.T10 (u.map s)) :
    fiberPair g (u.map s) a b =
    inner ℂ (C.product.frame (C.source s hs) a) (C.product.frame (C.source s hs) b) := by
  have hr (v : P.T10 (u.map s)) :=
    (fiberPair_re g (u.map s) a v).trans (h s hs a v).symm
  apply Complex.ext
  · exact hr b
  · have hi := hr (Complex.I • b)
    rw [fiberPair_smul_I, map_smul, inner_smul_right] at hi
    simpa using hi

/-- Lemma 4.27 for the actual endomorphisms of the pullback tangent bundle.
The fiber connection is arbitrary, in particular it can be the fiberwise
Chern connection. The Higgs and flat equations are those of the section. -/
theorem section_conj_adjoint
    (r : RealFormData P θ) (hk : ∀ s, ∀ Z ∈ r.k s, FiberKilling g s Z)
    (hK : IsTotalConnection P A D θ r.conjugate K)
    (hu : IsHiggsSection P u D θ) (hf : IsFlat u K)
    (N : FiberConnection P) (s : S) (a : B) (v w : P.T10 (u.map s)) :
    fiberPair g (u.map s) (N.higgsJet θ (u.map s) a v) w =
      fiberPair g (u.map s) v (N.conjugateJet r.conjugate (u.map s) a w) := by
  obtain ⟨F,hF⟩ := exists_unitary_cover u g (fun s => adapted_at P (u.map s))
  obtain ⟨i,hi⟩ := F.cover s
  let C := F.chart i
  have hs : s ∈ C.base.source := hi
  have herm : C.Unitary g := hF i
  let O := Centered.kahlerOperators g A D θ r.conjugate
  let M := C.data O
  have h : ∀ t ∈ C.base.target, M.KillingAt t :=
    fun _ ht => C.killing_of_real_form K A D r r.frame_expansion.direct_sections hk ht
  let b := C.product.baseFrame (C.product.over _ (C.source s hs)).1 a
  have hb : C.product.argument b (P.f (u.map s)) = a :=
    C.product.argument_center (C.product.over _ (C.source s hs)).1 a
  have hreg := C.smooth_fields hs O r.smooth b
  have hT : Regular (M.T b) (C.base s) := by
    refine ⟨hreg.1.of_le (by simp),?_⟩
    filter_upwards [C.base.open_target.eventually_mem (C.base.map_source hs)] with t ht
    rw [(M.real_decomposition t b).1]
    exact (h t ht b).1.add ((h t ht _).1.const_smul Complex.I)
  have hU : Regular (M.U b) (C.base s) := by
    refine ⟨hreg.2.of_le (by simp),?_⟩
    filter_upwards [C.base.open_target.eventually_mem (C.base.map_source hs)] with t ht
    rw [(M.real_decomposition t b).2]
    exact (h t ht b).1.neg.add ((h t ht _).1.const_smul Complex.I)
  have hadj : lin M.U b (C.base s) = ContinuousLinearMap.adjoint (M.higgs b (C.base s)) := by
    have z := C.higgsFlat O hs hK hu hf
    have h₀ := h (C.base s) (C.base.map_source hs)
    obtain ⟨ht,hb'⟩ := M.real_decomposition (C.base s) b
    unfold Chart.higgs lin jet
    rw [ht,hb']
    exact conj_adjoint (herm.data A D θ r.conjugate _ (C.base.map_source hs))
      (h₀ b).1 (h₀ _).1 (h₀ b).2 (h₀ _).2 (ht ▸ z.higgs b) (hb' ▸ (z.zeros b).2)
  let e := C.product.frame (C.source s hs)
  have t : e (N.higgsJet θ (u.map s) a v) = M.higgs b (C.base s) (e v) := by
    have q := C.higgs_jet O hs N b hT hu (e v)
    have h' : C.product.constant (e v) (u.map s) = v := by
      rw [C.product.constant_eq (C.source s hs)]
      exact e.symm_apply_apply v
    rw [h'] at q
    rw [← hb, N.jet_eq θ C.product (C.source s hs) b]
    exact q
  have d : e (N.conjugateJet r.conjugate (u.map s) a w) = lin M.U b (C.base s) (e w) := by
    have q := C.conjugate_jet O hs hK hf N b hU r.smooth hu (e w)
    have h' : C.product.constant (e w) (u.map s) = w := by
      rw [C.product.constant_eq (C.source s hs)]
      exact e.symm_apply_apply w
    rw [h'] at q
    rw [← hb,N.conjugateJet_eq r.conjugate r.smooth C.product (C.source s hs) b]
    exact q
  rw [herm.pair hs, herm.pair hs]
  change inner ℂ (e (N.higgsJet θ _ a v)) (e w) = inner ℂ (e v) (e (N.conjugateJet r.conjugate _ a w))
  rw [t,d,hadj]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The same identity when both quotient operators and the total connection
are built directly from the real connection and the metric-adapted field. -/
theorem section_conj_adjoint_of_connection (H : RealConnection B E P.f)
    (r : RealFormData P θ) (hk : ∀ s, ∀ Z ∈ r.k s, FiberKilling g s Z)
    (hu : IsHiggsSection P u (RealConnection.quotientDbar P H) θ)
    (hf : IsFlat u (totalConnection P H θ r.conjugate r.smooth))
    (N : FiberConnection P) (s : S) (a : B) (v w : P.T10 (u.map s)) :
    fiberPair g (u.map s) (N.higgsJet θ (u.map s) a v) w =
      fiberPair g (u.map s) v (N.conjugateJet r.conjugate (u.map s) a w) :=
  section_conj_adjoint r hk
    (totalConnection_spec P H _ _ θ r.conjugate r.smooth
      (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H))
    hu hf N s a v w

end NonlinearBKNMorphism.HarmonicMetric
