import NonlinearBKNMorphism.Geometry.Products.ProductKilling
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexHessian
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Holomorphic fields on individual product fibers

No transverse smoothness is assumed for a member of a real space of vector
fields. The simultaneous vertical coordinates of the two projections have
invertible complex differential, allowing direct comparison of the fields.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Products
open Graphs.ComplexCoordinates Graphs Graphs.SmoothMorphism
open Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.MultiComplexRegularity
open HarmonicMetric Bochner Subfibrations

set_option maxHeartbeats 1800000

universe u v v' w z z'

private theorem hol_of_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f A R : E → E} {x : E}
    (h : ContDiffAt ℝ ∞ f x)
    (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (i : Function.Injective (fderiv ℝ f x))
    (e : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = R y)
    (r : DifferentiableAt ℂ R x) : DifferentiableAt ℂ A x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have df := differentiableAt_jacobian_of_real_smooth d h
  have hi : Function.Injective (fderiv ℂ f x) := by
    rw [d.self_of_nhds.fderiv_restrictScalars ℝ] at i
    exact i
  have bij : Function.Bijective (fderiv ℂ f x).toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have inv : (fderiv ℂ f x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv,rfl⟩
  have dinv := (inv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
  apply ((dinv.comp x df).clm_apply r).congr_of_eventuallyEq
  filter_upwards [df.continuousAt.eventually inv.eventually_nhds,d,e] with y hy dy ey
  rw [dy.fderiv_restrictScalars ℝ] at ey
  exact (hy.inverse_apply_eq.mpr ey.symm).symm

section General

variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

variable {s : S} (A : FiberSections P s) (C : ProductChart P E) {x : X}

private def lifted (y : X) : P.T10 y := by
  classical
  exact if h : P.f y = s then A ⟨y,h⟩ else 0

def fiberReading (t : B) (w : E) := C.components (lifted A) (t,w)

/-- Pointwise holomorphicity in one adapted fiber chart at each point.
There is no inner product requirement on the model norm. -/
def FiberHolomorphicMember (P : ComplexFiberBundleOver B E X S Y) (s : S)
    (A : FiberSections P s) : Prop :=
  ∀ x, P.f x = s → ∃ C : ProductChart P E, x ∈ C.c.source ∧
    DifferentiableAt ℂ (fiberReading A C (C.c x).1) (C.c x).2

namespace Member

theorem read (hs : P.f x = s) (hx : x ∈ C.c.source) :
    fiberReading A C (C.c x).1 (C.c x).2 =
      realD (B × E) E C.g x (realVertical P x (A ⟨x,hs⟩)).val := by
  classical
  change C.components (lifted A) (C.c x) = _
  have e : lifted A x = A ⟨x,hs⟩ := by simp [lifted,hs]
  rw [C.components_frame (lifted A) hx,e,realVertical_eq]
  generalize A ⟨x,hs⟩ = v
  rw [← graph10_representative _ v,Bochner.realRepresentative_graph10]
  exact C.coordinate_graph hx _

theorem same {y : X} (hx : x ∈ C.c.source) (hy : y ∈ C.c.source)
    (e : P.f x = P.f y) : (C.c x).1 = (C.c y).1 := by rw [(C.over x hx).2,(C.over y hy).2,e]

def slice (t : B) (w : E) := C.c.symm (t,w)

theorem slice_smooth {t : B} {w : E} (hw : (t,w) ∈ C.c.target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ (slice C t) w := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ (fun a : E => (t,a)) w :=
    contMDiffAt_const.prodMk_space contMDiffAt_id
  exact (C.invAt hw).comp w hs

def back {t : B} {w : E} (hw : (t,w) ∈ C.c.target) (a : E) :
    verticalSpace B E P.f (slice C t w) := ⟨C.back (t,w) a,C.back_vertical hw a⟩

theorem slice_back {t : B} {w : E} (hw : (t,w) ∈ C.c.target) (a : E) :
    realD E (B × E) (slice C t) w a = (back C hw a).val := by
  let r := fun a : E => (t,a)
  have d : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) r w :=
    mdifferentiableAt_const.prodMk_space mdifferentiableAt_id
  have he := mfderiv_comp w ((C.invAt hw).mdifferentiableAt (by simp)) d
  have dr := (hasFDerivAt_const (𝕜 := ℝ) t w).prodMk (hasFDerivAt_id w)
  change HasFDerivAt r _ w at dr
  rw [mfderiv_eq_fderiv,dr.fderiv] at he
  exact DFunLike.congr_fun he a

theorem back_injective {t : B} {w : E} (hw : (t,w) ∈ C.c.target) :
    Function.Injective (back C hw) := by
  intro a b hab
  rw [← C.back_fiber hw a, ← C.back_fiber hw b]
  exact congrArg (fiberComponentD B E C.g (slice C t w)) (congrArg Subtype.val hab)

theorem back_complex {t : B} {w : E} (hw : (t,w) ∈ C.c.target) (a : E) :
    back C hw (Complex.I • a) = P.J (slice C t w) (back C hw a) :=
  Subtype.ext (C.back_complex hw a)

theorem back_field {t : B} {w : E} (hw : (t,w) ∈ C.c.target)
    (hs : P.f (slice C t w) = s) :
    back C hw (fiberReading A C t w) = realVertical P (slice C t w) (A ⟨slice C t w,hs⟩) := by
  have h := read A C hs (C.c.map_target hw)
  change fiberReading A C (C.c (C.c.symm (t,w))).1 (C.c (C.c.symm (t,w))).2 = _ at h
  rw [C.c.right_inv hw] at h
  apply C.fiber_injective (C.c.map_target hw)
  exact (C.back_fiber hw _).trans h

theorem read_after_map {D F M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    (f : M → X) (p : D → M) {y : D}
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,B × E) ∞ f (p y))
    (hp : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ p y)
    (hc : f (p y) ∈ C.c.source) (a : D) :
    fderiv ℝ (C.g ∘ (f ∘ p)) y a =
      realD (B × E) E C.g (f (p y)) (realD F (B × E) f (p y) (realD D F p y a)) := by
  rw [← realD_model, realD_comp y ((C.fiberAt hc).mdifferentiableAt (by simp))
    ((hf.comp y hp).mdifferentiableAt (by simp)), realD_comp y
      (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  rfl

end Member
end General

section Comparison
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

theorem fiberHolomorphicMember_iff (s : S) (A : FiberSections P s) :
    FiberHolomorphicMember P s A ↔ HolomorphicMember P s A := Iff.rfl

end Comparison

section Sum

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] chartsProdFiber smoothProdFiber productComplexBaseSmooth

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance memberProductRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 3500000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q

open AdaptedCoordinates

open HarmonicMetric
open NonlinearBKNMorphism.Coupling
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "L" => V × W

open Subfibrations Member
set_option synthInstance.maxHeartbeats 250000

theorem splitSections_holomorphic (s : S) (A : FiberSections P s) (B' : FiberSections Q s)
    (hA : FiberHolomorphicMember P s A) (hB : FiberHolomorphicMember Q s B') :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FiberHolomorphicMember T s (splitSections P Q s (A,B')) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let _ : ChartedSpace L L := chartedSpaceSelf L
  let _ : FiniteDimensional ℂ L := Module.Finite.of_restrictScalars_finite ℝ ℂ L
  intro x hx
  obtain ⟨C,hC,dc⟩ := hA x.val.1 hx
  obtain ⟨D,hD,dd⟩ := hB x.val.2 (x.property.symm.trans hx)
  obtain ⟨K,hK⟩ := product_at T x
  refine ⟨K,hK,?_⟩
  let t := (K.c x).1
  let z := (K.c x).2
  let p := Member.slice K t
  let F := π₁ ∘ p
  let G' := π₂ ∘ p
  let f := C.g ∘ F
  let r := D.g ∘ G'
  let a := (C.c x.val.1).1
  let b := (D.c x.val.2).1
  let q := fun y => (f y,r y)
  let Z' := fiberReading (splitSections P Q s (A,B')) K t
  let Y' := fun y => (fiberReading A C a (f y),fiberReading B' D b (r y))
  have hz : (t,z) ∈ K.c.target := K.c.map_source hK
  have hp : p z = x := K.c.left_inv hK
  have hF : F z = x.val.1 := congrArg π₁ hp
  have hG : G' z = x.val.2 := congrArg π₂ hp
  have hf : F z ∈ C.c.source := hF.symm ▸ hC
  have hr : G' z ∈ D.c.source := hG.symm ▸ hD
  have dp := Member.slice_smooth K hz
  have df := ((product_smooth P Q).left (p z)).comp z dp
  have dg := ((product_smooth P Q).right (p z)).comp z dp
  have di : ContinuousAt (fun y : L => (t,y)) z := continuousAt_const.prodMk continuousAt_id
  have smooth : ContDiffAt ℝ ∞ q z :=
    (contMDiffAt_iff_contDiffAt.mp ((C.fiberAt hf).comp z df)).prodMk
      (contMDiffAt_iff_contDiffAt.mp ((D.fiberAt hr).comp z dg))
  have hq : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ q y ∧ Function.Injective (fderiv ℝ q y) ∧
      fderiv ℝ q y (Z' y) = Y' y := by
    filter_upwards [di.eventually (K.c.open_target.eventually_mem hz),
      df.continuousAt.eventually (C.c.open_source.eventually_mem hf),
      dg.continuousAt.eventually (D.c.open_source.eventually_mem hr)] with y hy hcy hdy
    have dy := Member.slice_smooth K hy
    let J := relativeEquiv P Q (p y)
    let I := Member.back K hy
    have d₁ : DifferentiableAt ℝ f y := mdifferentiableAt_iff_differentiableAt.mp
      (((C.fiberAt hcy).comp y (((product_smooth P Q).left (p y)).comp y dy)).mdifferentiableAt
        (by simp))
    have d₂ : DifferentiableAt ℝ r y := mdifferentiableAt_iff_differentiableAt.mp
      (((D.fiberAt hdy).comp y (((product_smooth P Q).right (p y)).comp y dy)).mdifferentiableAt
        (by simp))
    have dv (v : L) : fderiv ℝ q y v =
        (realD (B × V) V C.g (F y) (J (I v)).1.val,
         realD (B × W) W D.g (G' y) (J (I v)).2.val) := by
      have e : fderiv ℝ q y = (fderiv ℝ f y).prod (fderiv ℝ r y) :=
        (d₁.hasFDerivAt.prodMk d₂.hasFDerivAt).fderiv
      rw [e]
      have h₁ := Member.read_after_map C π₁ p ((product_smooth P Q).left (p y)) dy hcy v
      have h₂ := Member.read_after_map D π₂ p ((product_smooth P Q).right (p y)) dy hdy v
      have eb : realD L E p y v = (I v).val := Member.slice_back K hy v
      rw [eb] at h₁ h₂
      exact Prod.ext h₁ h₂
    refine ⟨differentiableAt_complex_of_real (d₁.prodMk d₂) ?_,?_,?_⟩
    · intro v
      have e : J (I (Complex.I • v)) = verticalJ (p y) (J (I v)) := by
        have he : I (Complex.I • v) = (T).J (p y) (I v) := Member.back_complex K hy v
        rw [he]
        exact relativeJ_val P Q _ _
      rw [dv,dv,e]
      exact Prod.ext (C.cr _ hcy (J (I v)).1) (D.cr _ hdy (J (I v)).2)
    · intro v w h
      rw [dv,dv] at h
      apply Member.back_injective K hy
      apply J.injective
      exact Prod.ext (C.fiber_injective hcy (congrArg Prod.fst h))
        (D.fiber_injective hdy (congrArg Prod.snd h))
    · have hs : (T).f (p y) = s := by
        have cy := K.projection hy
        change (T).f (p y) = K.d.symm t at cy
        rw [cy,show t = K.d ((T).f x) from (K.over x hK).2,K.d.left_inv (K.over x hK).1,hx]
      have hs₁ : P.f (F y) = s := hs
      have hs₂ : Q.f (G' y) = s := (p y).property.symm.trans hs
      have ea : a = (C.c (F y)).1 := Member.same C hC hcy (hx.trans hs₁.symm)
      have eb : b = (D.c (G' y)).1 := Member.same D hD hdy
        ((x.property.symm.trans hx).trans hs₂.symm)
      have ej : J (I (Z' y)) =
          (realVertical P (F y) (A ⟨F y,hs₁⟩), realVertical Q (G' y) (B' ⟨G' y,hs₂⟩)) := by
        have e : I (Z' y) = realVertical T (p y) (splitSections P Q s (A,B') ⟨p y,hs⟩) :=
          Member.back_field (splitSections P Q s (A,B')) K hy hs
        rw [e]
        exact verticalPair10_inverse P Q (p y) (A ⟨F y,hs₁⟩) (B' ⟨G' y,hs₂⟩)
      unfold Y'
      rw [dv,ej,ea,eb]
      exact Prod.ext (Member.read A C hs₁ hcy).symm (Member.read B' D hs₂ hdy).symm
  refine hol_of_push (f := q) (x := z) (A := Z') (R := Y') smooth (hq.mono fun _ h => h.1)
    hq.self_of_nhds.2.1 (hq.mono fun _ h => h.2.2) ?_
  have dq := hq.self_of_nhds.1
  have ed : DifferentiableAt ℂ (fiberReading A C a) (f z) := by
    unfold f
    rw [Function.comp_apply,hF]
    exact dc
  have er : DifferentiableAt ℂ (fiberReading B' D b) (r z) := by
    unfold r
    rw [Function.comp_apply,hG]
    exact dd
  exact (ed.comp z dq.fst).prodMk (er.comp z dq.snd)

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)
    (hd : ∀ s, ∀ A ∈ d.k s, FiberHolomorphicMember P s A)
    (he : ∀ s, ∀ A ∈ e.k s, FiberHolomorphicMember Q s A)

include hd he in
theorem productRealSpace_holomorphic :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ productRealSpace P Q d e s, FiberHolomorphicMember T s A := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rintro s _ ⟨a,ha,rfl⟩
  exact splitSections_holomorphic P Q s a.1 a.2 (hd s _ ha.1) (he s _ ha.2)

include hd he in
theorem productRealForm_holomorphic [PreconnectedSpace Y] [PreconnectedSpace U] :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ (productRealForm P Q H G d e).k s, FiberHolomorphicMember T s A :=
  productRealSpace_holomorphic P Q d e hd he

end Sum

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] chartsProdFiber smoothProdFiber productComplexBaseSmooth

open NzLean.RelativelyKahlerFibrations.Definition42

/-- The real spaces of the product consist entirely of holomorphic
Killing fields, with the metric that is the sum of the two pullbacks. -/
theorem product_holomorphic_killing [PreconnectedSpace Y] [PreconnectedSpace U]
    (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)
    (h₁ : ∀ s, ∀ A ∈ d.k s, FiberHolomorphicMember P s A ∧ FiberKilling g s A)
    (h₂ : ∀ s, ∀ B' ∈ e.k s, FiberHolomorphicMember Q s B' ∧ FiberKilling h s B') :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ (productRealForm P Q H G d e).k s,
      FiberHolomorphicMember (productBundle P Q) s A ∧ FiberKillingModel (productMetric P Q g h) s A :=
  fun s A ha => ⟨productRealForm_holomorphic P Q H G d e
    (fun r v hv => (h₁ r v hv).1) (fun r v hv => (h₂ r v hv).1) s A ha,
    product_killing_of_holomorphic P Q H G g h d e
      (fun r v hv => (h₁ r v hv).2) (fun r v hv => (h₂ r v hv).2)
      (fun r v hv => (h₁ r v hv).1) (fun r v hv => (h₂ r v hv).1) s A ha⟩

end NonlinearBKNMorphism.Products
