import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import NonlinearBKNMorphism.Geometry.Correspondence.ProductHodge
import NonlinearBKNMorphism.Geometry.Correspondence.SourceCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.CompactProduct
import NonlinearBKNMorphism.Geometry.Correspondence.SourceDegree

/-!
# The morphism correspondence for a compact semi-Kähler source

The Hermitian form on the source gives the volume, the signed exterior
degree and a closed bivector density. A subordinate cover on the base
and a finite cover on the compact model fiber give product coordinates.
Closedness is expressed by the exterior derivative on smooth plots of
the source. All integration charts are constructed in the proof.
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
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)


local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X] [Nonempty S]
    (reg : SourcePower.Regular H h)
    (power : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))
    {m₁ : FiberComoment B V P.f} {m₂ : FiberComoment B W Q.f}
    (law₁ : m₁.HamiltonianLaw Ω₁) (law₂ : m₂.HamiltonianLaw Ω₂)
    (pr₁ : m₁.Parallel H) (pr₂ : m₂.Parallel G)

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

local notation "cont" => SourcePower.Regular.continuous H h reg
local notation "μ" => sourceVolume H h cont
open Bochner.ProductCoordinates

include power smooth₁ smooth₂ closed₁ closed₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
  law₁ law₂ pr₁ pr₂ in
/-- Theorem 1.12. One pair of closed basic corrections works for every
fiberwise holomorphic map, with the exterior degree of the graph. -/
theorem semiKahler_hodge [ConnectedSpace Y] [ConnectedSpace U]
    (ρ : CurvatureAction c m₁) (ρ' : CurvatureAction d m₂)
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      (Subfibrations.ClosedTwo z.1 ∧ Subfibrations.ClosedTwo z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : CompactSpace Y := compact_fiber P
  obtain ⟨σ,δ,_,_,_,_,A,C,hA,hC,_,_,⟨R⟩⟩ :=
    exists_regular_product P (Module.finBasis ℝ B) (Module.finBasis ℝ V)
  obtain ⟨T,D,a,q⟩ := SourcePower.product_atlas H g₁ g₂ h R reg hn
    (SourcePower.closed_of_plots H g₁ h _ hn reg power)
  have ht' := product_hodge h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ closed₁ closed₂ T q.jac cont a D q.forward q.inverse
    hC.jac hC.forward hC.inverse q.projects hA.jac hA.forward hA.inverse q.first q.second
    law₁ law₂ pr₁ pr₂ ρ ρ' hn
  have he (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic) :=
    F.metricDegree_eq_wedgeDegree hf H G g₁ g₂ h cont θ η θbar ηbar hs ht ind₁ ind₂
      (continuousForm_of_smooth smooth₁) (continuousForm_of_smooth smooth₂) hn
  simp only [he] at ht'
  exact ht'

variable (pres₁ : PreservesFiberForm g₁ H) (pres₂ : PreservesFiberForm g₂ G)
    (f₁ : FiberAction c m₁) (f₂ : FiberAction d m₂)

local notation "CC" => (F.unitaryChart mGraph hf)

include power smooth₁ smooth₂ pres₁ pres₂ f₁ f₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
/-- Theorem 6.10(ii) with a parallel fiberwise comoment. No curvature
potential or closed extension is required in this implication. -/
theorem semiKahler_anomaly [Nonempty Y] (hn : 0 < sourceDim B V) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : CompactSpace Y := compact_fiber P
  obtain ⟨σ,δ,_,_,_,_,A,C,hA,hC,_,_,⟨R⟩⟩ :=
    exists_regular_product P (Module.finBasis ℝ B) (Module.finBasis ℝ V)
  obtain ⟨T,D,a,q⟩ := SourcePower.product_atlas H g₁ g₂ h R reg hn
    (SourcePower.closed_of_plots H g₁ h _ hn reg power)
  obtain ⟨idx,maps⟩ := q.maps
  exact product_anomaly F hf h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ T q.jac cont a D q.forward q.inverse hC.jac hC.forward hC.inverse
    q.projects hA.jac hA.forward hA.inverse q.first q.second
    law₁ law₂ pr₁ pr₂ pres₁ pres₂ f₁ f₂ idx maps

/-- The Higgs locus of zero uncorrected exterior degree. -/
def HiggsOfZeroWedgeDegree : Prop :=
  ∃ u : F.IsHiggs I₁ I₂ T₁ T₂,
    let hf := F.fiberwise_of_pseudoholomorphic I₁ I₂ u.1
    (F.unitaryChart mGraph hf).wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf)
      (continuous_sourceMetric H h cont) I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ 0 0 = 0

include power smooth₁ smooth₂ pres₁ pres₂ f₁ f₂
  ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ law₁ law₂ pr₁ pr₂ in
theorem semiKahler_iff_zero [Nonempty Y]
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂ ↔
      HiggsOfZeroWedgeDegree (Ω₁ := Ω₁) (Ω₂ := Ω₂) (g₁ := g₁) (g₂ := g₂)
        (θ := θ) (η := η) (G := G) F h hs ht reg := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : CompactSpace Y := compact_fiber P
  obtain ⟨σ,δ,_,_,_,_,A,C,hA,hC,_,_,⟨R⟩⟩ :=
    exists_regular_product P (Module.finBasis ℝ B) (Module.finBasis ℝ V)
  obtain ⟨T,D,a,q⟩ := SourcePower.product_atlas H g₁ g₂ h R reg hn
    (SourcePower.closed_of_plots H g₁ h _ hn reg power)
  let e := productDegreeZeroEquiv h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ T q.jac cont a D q.forward q.inverse hC.jac hC.forward hC.inverse
    q.projects hA.jac hA.forward hA.inverse q.first q.second
    law₁ law₂ pr₁ pr₂ pres₁ pres₂ f₁ f₂ Z₁ Z₂ hn
  have he (hf : F.FiberwiseHolomorphic) :=
    F.metricDegree_eq_wedgeDegree hf H G g₁ g₂ h cont θ η θbar ηbar hs ht ind₁ ind₂
      (continuousForm_of_smooth smooth₁) (continuousForm_of_smooth smooth₂) hn
  have p : F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂ ↔
      F.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ mGraph ω₁ ω₂ μ :=
    ⟨fun hF => (e ⟨F,hF⟩).property, fun hF => (e.symm ⟨F,hF⟩).property⟩
  unfold HiggsOfDegreeZero at p
  simp only [he] at p
  exact p

/-- Theorem 1.13 at zero basic correction. The two sets are subtypes of
the same space of smooth maps. Both directions preserve the map. -/
def semiKahlerDegreeZeroEquiv [Nonempty Y]
    (Z₁ : Corrected c Ω₁ 0) (Z₂ : Corrected d Ω₂ 0)
    (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // HiggsOfZeroWedgeDegree (Ω₁ := Ω₁) (Ω₂ := Ω₂)
      (g₁ := g₁) (g₂ := g₂) (θ := θ) (η := η) (G := G) F h hs ht reg} :=
  let p := fun F => semiKahler_iff_zero F h c d hs ht ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂
    smooth₁ smooth₂ reg power law₁ law₂ pr₁ pr₂ pres₁ pres₂ f₁ f₂ Z₁ Z₂ hn
  { toFun := fun F => ⟨F.val,(p F.val).mp F.property⟩
    invFun := fun F => ⟨F.val,(p F.val).mpr F.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end NonlinearBKNMorphism.Graphs.Hamiltonian
