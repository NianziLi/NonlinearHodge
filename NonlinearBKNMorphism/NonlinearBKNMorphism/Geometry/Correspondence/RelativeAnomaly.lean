import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian
import NonlinearBKNMorphism.Geometry.Correspondence.SemiKahlerHodge
import NonlinearBKNMorphism.Geometry.Correspondence.PlotPowerAction

/-!
# Morphisms under symplectic transport

In Theorem 6.10(ii) and Remark 6.11 the comoments refer only to the
vertical Kähler forms. Projecting both arguments gives the smooth
extensions used in the proof. Their components on two vertical and
one arbitrary vector satisfy the exterior derivative equation by
preservation of the fiber forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

/-- A pointwise metric on a real vector space with complex structure.
The linear forms ℓ - i ℓ ∘ J separate points. -/
private def pointMetric {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (J : A →ₗ[ℝ] A) (hJ : ∀ x, J (J x) = -x) : Hermitian A J := by
  let e := (Module.finBasis ℝ A).equivFun
  let z (x : A) (i : Fin (Module.finrank ℝ A)) : ℂ :=
    ⟨e x i,-e (J x) i⟩
  have az (x y : A) (i) : z (x + y) i = z x i + z y i := by
    apply Complex.ext <;> simp [z]
    ring
  have sz (c : ℝ) (x : A) (i) : z (c • x) i = (c : ℂ) * z x i := by
    apply Complex.ext <;> simp [z]
  have jz (x : A) (i) : z (J x) i = Complex.I * z x i := by
    apply Complex.ext <;> simp [z,hJ]
  refine ⟨LinearMap.mk₂ ℝ (fun x y => ∑ i, star (z x i) * z y i)
    (by intros; simp [az,add_mul,Finset.sum_add_distrib])
    (by intros; simp [sz,Complex.real_smul,Finset.mul_sum,mul_assoc])
    (by intros; simp [az,mul_add,Finset.sum_add_distrib])
    (by intros; simp [sz,Complex.real_smul,Finset.mul_sum,mul_left_comm]),?_,?_,?_⟩
  · intro x y
    simp [jz,Finset.mul_sum,mul_left_comm]
  · intro x y
    simp [star_sum,mul_comm]
  · intro x hx
    simp only [LinearMap.mk₂_apply,Complex.re_sum,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
    have h : e x ≠ 0 := fun hc => hx (e.injective (hc.trans (map_zero e).symm))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine Finset.sum_pos' (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      ⟨i,Finset.mem_univ _,?_⟩
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hi) (mul_self_nonneg _)

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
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
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

variable {R T : Type u}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)]
    [∀ z, Module ℝ (M z)] [∀ z, IsScalarTower ℝ ℂ (M z)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {E' ι' : Z → Type*} [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : (x : X) → Presentation g₁ H θ θbar x R (L x) (E x) (ι x))
    (d : (z : Z) → Presentation g₂ G η ηbar z T (M z) (E' z) (ι' z))
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    [FiniteDimensional ℝ B]
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]

local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X] [Nonempty S]
    (reg : SourcePower.Regular H h)
    (power : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))
    {m₁ : FiberComoment B V P.f} {m₂ : FiberComoment B W Q.f}
    (law₁ : RelativeLaw g₁ m₁) (law₂ : RelativeLaw g₂ m₂)
    (pr₁ : m₁.Parallel H) (pr₂ : m₂.Parallel G)

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "cont" => SourcePower.Regular.continuous H h reg
local notation "μ" => sourceVolume H h cont
open Bochner.ProductCoordinates

variable (pres₁ : PreservesFiberForm g₁ H) (pres₂ : PreservesFiberForm g₂ G)
    (f₁ : FiberAction c m₁) (f₂ : FiberAction d m₂)

local notation "CC" => (F.unitaryChart mGraph hf)

include power pres₁ pres₂ f₁ f₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- Theorem 6.10(ii) for a compact semi-Kähler source. -/
theorem relative_anomaly [Nonempty Y] (hn : 0 < sourceDim B V) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  exact semiKahler_anomaly F hf h c d hs ht
    (connectionTwo_induces g₁ H) (connectionTwo_induces g₂ G) flat₁ higgs₁ flat₂ higgs₂
    (connectionTwo_smooth g₁ H) (connectionTwo_smooth g₂ G) reg power
    (law₁.canonical H) (law₂.canonical G) pr₁ pr₂ pres₁ pres₂ f₁ f₂ hn

omit [Nonempty S] in
include pres₁ pres₂ f₁ f₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ hf in
/-- Remark 6.11. The base carries the semi-Kähler metric. The auxiliary
pointwise source metric is used only to write the normal projection. -/
theorem base_flat_to_higgs [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (hF : F.IsFlat D₁ D₂) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  let _ := realBaseSmooth B S
  let h := fun x => pointMetric _ ((inducedJ P H).square x)
  have hu := unitaryFrame_spec ωS hS
  have e := closedPower_of_plots hS hu (realReference B) hn hd
  have fc := powerFrameCharts hS hu (realReference B) hn e
  have i₁ := connectionTwo_induces g₁ H
  have i₂ := connectionTwo_induces g₂ G
  have s₁ : Subfibrations.SmoothTwo (connectionTwo g₁ H) := connectionTwo_smooth g₁ H
  have s₂ : Subfibrations.SmoothTwo (connectionTwo g₂ G) := connectionTwo_smooth g₂ G
  have p₁ := f₁.localParallel hs (law₁.canonical H) pr₁ i₁
  have p₂ := f₂.localParallel ht (law₂.canonical G) pr₂ i₂
  exact intrinsic_flat_to_higgs c d hs ht i₁ i₂ flat₁ higgs₁ flat₂ higgs₂ _ s₁ s₂ p₁ p₂ fc
    (fun _ => contMDiffOn_chart) F hf h (Module.finBasis ℝ (B × V)).addHaar
    (pres₁.mixed_closed i₁ s₁) (pres₂.mixed_closed i₂ s₂) hF

end NonlinearBKNMorphism.Graphs.Hamiltonian
