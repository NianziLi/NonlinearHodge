import NonlinearBKNMorphism.Geometry.Products.KillingNaturality
import NonlinearBKNMorphism.Geometry.Products.KillingChart
import NonlinearBKNMorphism.Geometry.Products.ProductRealForm
import NonlinearBKNMorphism.Geometry.Products.ProductMetric

/-!
# The real Killing fields of a fiber product

Project a general local parametrization of the product fiber to both
factors. In vertical coordinates these maps give the two blocks of its
differential and the two summands of the pulled-back metric.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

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

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance killingProductRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 2600000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q

open AdaptedCoordinates


open HarmonicMetric
open NonlinearBKNMorphism.Coupling
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "L" => V × W

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

set_option synthInstance.maxHeartbeats 200000

/-- Killing fields from the two fibers give a Killing field for the sum
metric. No product condition is imposed on the chart used for the test. -/
theorem splitSections_killing (s : S) (A : FiberSections P s) (B' : FiberSections Q s)
    (hA : FiberKilling g s A) (hB : FiberKilling h s B')
    (dA : KillingChart.Regular A) (dB : KillingChart.Regular B') :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FiberKillingModel (productMetric P Q g h) s (splitSections P Q s (A,B')) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let _ : ChartedSpace L L := chartedSpaceSelf L
  intro p z Z' k hp
  let F := π₁ ∘ p
  let G' := π₂ ∘ p
  have hs : P.f (F z) = s := hp.self_of_nhds.2.choose
  have ht : Q.f (G' z) = s := (p z).property.symm.trans hs
  obtain ⟨C,hC,dr⟩ := dA (F z) hs
  obtain ⟨D,hD,dt⟩ := dB (G' z) ht
  let f := C.g ∘ F
  let r := D.g ∘ G'
  let b := (C.c (F z)).1
  let c := (D.c (G' z)).1
  have df := ((product_smooth P Q).left (p z)).comp z hp.self_of_nhds.1
  have dg := ((product_smooth P Q).right (p z)).comp z hp.self_of_nhds.1
  have hz : ∀ᶠ y in 𝓝 z, Function.Injective ((fderiv ℝ f y).prod (fderiv ℝ r y)) ∧
      fderiv ℝ f y (Z' y) = KillingChart.field A C b (f y) ∧
      fderiv ℝ r y (Z' y) = KillingChart.field B' D c (r y) ∧
      ∀ v w, k y v w =
        KillingChart.metric g C b (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) +
        KillingChart.metric h D c (r y) (fderiv ℝ r y v) (fderiv ℝ r y w) := by
    filter_upwards [hp,df.continuousAt.eventually (C.c.open_source.eventually_mem hC),
      dg.continuousAt.eventually (D.c.open_source.eventually_mem hD)] with y hy hcy hdy
    obtain ⟨dy,hy,e,he,_,hZ,hk⟩ := hy
    have h₁ : P.f (F y) = s := hy
    have h₂ : Q.f (G' y) = s := (p y).property.symm.trans hy
    have eb : b = (C.c (F y)).1 := KillingChart.axis_same C hC hcy (hs.trans h₁.symm)
    have ec : c = (D.c (G' y)).1 := KillingChart.axis_same D hD hdy (ht.trans h₂.symm)
    let J := relativeEquiv P Q (p y)
    have da (v : L) : fderiv ℝ f y v =
        realD (B × V) V C.g (F y) (J (e v)).1.val := by
      have q := KillingChart.read_after_map C π₁ p ((product_smooth P Q).left (p y)) dy hcy v
      change _ = realD (B × V) V C.g (F y)
        (realD E (B × V) π₁ (p y) (e v).val)
      rw [he]
      exact q
    have db (v : L) : fderiv ℝ r y v =
        realD (B × W) W D.g (G' y) (J (e v)).2.val := by
      have q := KillingChart.read_after_map D π₂ p ((product_smooth P Q).right (p y)) dy hdy v
      change _ = realD (B × W) W D.g (G' y)
        (realD E (B × W) π₂ (p y) (e v).val)
      rw [he]
      exact q
    have ej : J (e (Z' y)) =
        (realVertical P (F y) (A ⟨F y,h₁⟩), realVertical Q (G' y) (B' ⟨G' y,h₂⟩)) := by
      rw [hZ,← realVertical_eq]
      exact verticalPair10_inverse P Q (p y) (A ⟨F y,h₁⟩) (B' ⟨G' y,h₂⟩)
    refine ⟨?_,?_,?_,?_⟩
    · intro v w hv
      apply e.injective
      apply J.injective
      have e₁ : fderiv ℝ f y v = fderiv ℝ f y w := congrArg Prod.fst hv
      have e₂ : fderiv ℝ r y v = fderiv ℝ r y w := congrArg Prod.snd hv
      rw [da,da] at e₁
      rw [db,db] at e₂
      exact Prod.ext (C.fiber_injective hcy e₁) (D.fiber_injective hdy e₂)
    · rw [da,ej,eb]
      exact (KillingChart.read_field A C h₁ hcy).symm
    · rw [db,ej,ec]
      exact (KillingChart.read_field B' D h₂ hdy).symm
    · intro v w
      have hj : relativeEquiv P Q (p y) ((T).J (p y) (e w)) = verticalJ (p y) (J (e w)) :=
        relativeJ_val P Q (p y) (e w)
      rw [hk,productMetric_apply P Q g h,hj,da,da,db,db,eb,ec]
      exact (congrArg₂ (· + ·)
        (KillingChart.read_metric g C hcy (J (e v)).1 (J (e w)).1)
        (KillingChart.read_metric h D hdy (J (e v)).2 (J (e w)).2)).symm
  exact metricLieReal_pair (KillingChart.metric g C b) (KillingChart.metric h D c)
    f r (KillingChart.field A C b) (KillingChart.field B' D c) Z' k z
    ((KillingChart.metric_smooth g C hC).differentiableAt (by simp))
    ((KillingChart.metric_smooth h D hD).differentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.mp ((C.fiberAt hC).comp z df)).of_le (by simp))
    ((contMDiffAt_iff_contDiffAt.mp ((D.fiberAt hD).comp z dg)).of_le (by simp))
    dr dt hz.self_of_nhds.1 (hz.mono fun _ hy => hy.2)
    (KillingChart.test g A C hA hs hC) (KillingChart.test h B' D hB ht hD)

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)
    (hk : ∀ s, ∀ A ∈ d.k s, FiberKilling g s A)
    (hl : ∀ s, ∀ B' ∈ e.k s, FiberKilling h s B')
    (dk : ∀ s, ∀ A ∈ d.k s, KillingChart.Regular A)
    (dl : ∀ s, ∀ B' ∈ e.k s, KillingChart.Regular B')

include hk hl dk dl in
/-- Every element of the direct sum is Killing. The regularity assumption
on arbitrary elements of the real spaces is just fiber differentiability. -/
theorem productRealSpace_killing :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ productRealSpace P Q d e s, FiberKillingModel (productMetric P Q g h) s A := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rintro s _ ⟨a,ha,rfl⟩
  exact splitSections_killing P Q g h s a.1 a.2 (hk s _ ha.1) (hl s _ ha.2)
    (dk s _ ha.1) (dl s _ ha.2)

include hk hl dk dl in
theorem productRealForm_killing [PreconnectedSpace Y] [PreconnectedSpace U] :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ (productRealForm P Q H G d e).k s, FiberKillingModel (productMetric P Q g h) s A :=
  productRealSpace_killing P Q g h d e hk hl dk dl

include hk hl in
/-- The generators of the product Higgs field itself are Killing without
any additional regularity assumption on unused members of the real spaces. -/
theorem product_intrinsic_killing :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s b, FiberKillingModel (productMetric P Q g h) s (fun t =>
      Hamiltonian.intrinsic (productHiggs P Q θ η)
        (productConjugate P Q H G θ η d.conjugate e.conjugate d.smooth e.smooth)
        t.val b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s b
  let a : FiberSections P s := fun x => Hamiltonian.intrinsic θ d.conjugate x.val b
  let a' : FiberSections Q s := fun x => Hamiltonian.intrinsic η e.conjugate x.val b
  have h₀ : splitSections P Q s (a,a') =
      (fun t : {t : R // (T).f t = s} => Hamiltonian.intrinsic (productHiggs P Q θ η)
        (productConjugate P Q H G θ η d.conjugate e.conjugate d.smooth e.smooth) t.val b) := by
    funext t
    apply (verticalPair10 P Q t.val).injective
    refine ((verticalPair10 P Q t.val).apply_symm_apply _).trans ?_
    rw [Hamiltonian.intrinsic,map_smul,map_sub,productHiggs_pair,productConjugate_pair]
    rfl
  rw [← h₀]
  exact splitSections_killing P Q g h s a a' (hk s a (d.intrinsic_mem s b))
    (hl s a' (e.intrinsic_mem s b)) (KillingChart.regular_intrinsic d s b)
    (KillingChart.regular_intrinsic e s b)

/-- The usual fiberwise holomorphicity test on a section of one
fiber, using the fiber coordinate of a product chart. -/
def HolomorphicMember (s : S) (A : FiberSections P s) : Prop :=
  ∀ x, P.f x = s → ∃ C : Linearization.Curved.ProductChart P V, x ∈ C.c.source ∧
    DifferentiableAt ℂ (KillingChart.field A C (C.c x).1) (C.c x).2

theorem HolomorphicMember.regular (s : S) (A : FiberSections P s)
    (hA : HolomorphicMember P s A) : KillingChart.Regular A := by
  intro x hx
  obtain ⟨C,hC,h⟩ := hA x hx
  exact ⟨C,hC,h.restrictScalars ℝ⟩

include hk hl in
/-- In the hypotheses of the paper each member of the real space is a
holomorphic Killing field on its own fiber. The whole direct sum has the
Killing property, without any restriction to the frame generators. -/
theorem product_killing_of_holomorphic [PreconnectedSpace Y] [PreconnectedSpace U]
    (hd : ∀ s, ∀ A ∈ d.k s, HolomorphicMember P s A)
    (he : ∀ s, ∀ B' ∈ e.k s, HolomorphicMember Q s B') :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ (productRealForm P Q H G d e).k s, FiberKillingModel (productMetric P Q g h) s A :=
  productRealForm_killing P Q H G g h d e hk hl
    (fun s a ha => HolomorphicMember.regular P s a (hd s a ha))
    (fun s b hb => HolomorphicMember.regular Q s b (he s b hb))

end
end NonlinearBKNMorphism.Products
