import NonlinearBKNMorphism.Geometry.Correspondence.BalancedMorphism

/-!
# The identity on maps at zero degree

No connectedness is needed once the horizontal correction is given.
The canonical coupling forms supply zero corrections, including for
disconnected fibers.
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

universe u v v' w z z' j j'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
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
    [NormedAddCommGroup R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : UnifiedCharts.{u,v,w,z,j} g₁ H θ θbar R)
    (d : UnifiedCharts.{u,v',w,z',j'} g₂ G η ηbar T)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)

local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

local instance bcRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance bcB : MeasurableSpace B := borel B
local instance bcV : MeasurableSpace V := borel V
local instance bcS : MeasurableSpace S := borel S
local instance bcX : MeasurableSpace X := borel X
local instance bcBB : BorelSpace B := ⟨rfl⟩
local instance bcBV : BorelSpace V := ⟨rfl⟩
local instance bcBS : BorelSpace S := ⟨rfl⟩
local instance bcBX : BorelSpace X := ⟨rfl⟩

variable [CompactSpace X]
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

local notation "μ" => sourceVolume H h cont

local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))

namespace UnifiedCharts

variable (hb : EitherBalance (P := P) H)

include hb smooth₁ smooth₂ ind₁ ind₂ in
theorem energy_of_corrections
    {w₁ w₂ : Subfibrations.TwoForm B S}
    (corr₁ : Corrected c.presentation Ω₁ w₁) (corr₂ : Corrected d.presentation Ω₂ w₂) :
    MorphismEnergy h c d cont Ω₁ Ω₂ (w₁,w₂) := by
  intro F hf
  dsimp only
  by_cases hn : 0 < sourceDim B V
  · have he := degree_identity_of_corrected F hf h c.presentation d.presentation
      c.conjugate d.conjugate corr₁ corr₂ ind₁ ind₂ c.flat c.higgs d.flat d.higgs
      smooth₁ smooth₂ (sourceAtlas H h cont) (sourceAtlas_regular H h cont) cont hn
    have hw := F.metricDegree_eq_wedgeDegree hf H G g₁ g₂ h cont θ η θbar ηbar
      c.conjugate d.conjugate ind₁ ind₂ (continuousForm_of_smooth smooth₁)
      (continuousForm_of_smooth smooth₂) hn
    simp only [hw] at he
    exact ⟨he.1,fun hF => ⟨he.2.1 hF,flat_to_higgs F hf c d hb hF⟩,he.2.2⟩
  have hz := Nat.eq_zero_of_not_pos hn
  let C := F.unitaryChart mGraph hf
  have e := C.energies_empty I₂ T₁ T₂ D₁ D₂ hz
  have e₁ : Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) = fun _ => 0 :=
    funext fun x => (e x).1
  have e₂ : Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) = fun _ => 0 :=
    funext fun x => (e x).2.1
  have hd := C.wedgeDegree_empty (F.unitaryChart_isUnitaryFor mGraph hf)
    (continuous_sourceMetric H h cont) hz I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic w₁) (basic w₂)
  rw [e₁,e₂,integral_zero,hd]
  exact ⟨by simp,fun _ => ⟨rfl,F.higgs_empty mGraph hz I₂ T₁ T₂⟩,
    fun _ => ⟨le_rfl,fun _ => rfl,fun _ => F.flat_empty hz D₁ D₂⟩⟩

include hb in
theorem coupling_energy :
    MorphismEnergy h c d cont c.coupling d.coupling (0,0) :=
  energy_of_corrections h c d c.induces d.induces c.smooth d.smooth cont hb c.corrected d.corrected

variable (reg : SourcePower.Regular H h)

include hb in
theorem iff_zero_of_either :
    F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂ ↔
    HiggsOfZeroWedgeDegree (Ω₁ := c.coupling) (Ω₂ := d.coupling)
      (g₁ := g₁) (g₂ := g₂) (θ := θ) (η := η) (G := G) F h c.conjugate d.conjugate reg := by
  have e := coupling_energy h c d (SourcePower.Regular.continuous H h reg) hb
  constructor
  · rintro ⟨hf,hF⟩
    have h₁ := (e F hf).2.1 hF
    exact ⟨h₁.2,h₁.1⟩
  · rintro ⟨hg,hz⟩
    have hf := F.fiberwise_of_pseudoholomorphic I₁ I₂ hg.1
    exact ⟨hf,((e F hf).2.2 hg).2.mpr hz⟩

/-- The equivalence preserves the underlying smooth morphism. -/
def flatEquiv_of_either :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // HiggsOfZeroWedgeDegree (Ω₁ := c.coupling) (Ω₂ := d.coupling)
      (g₁ := g₁) (g₂ := g₂) (θ := θ) (η := η) (G := G) F h c.conjugate d.conjugate reg} :=
  { toFun := fun F => ⟨F.val,(iff_zero_of_either F.val h c d hb reg).mp F.property⟩
    invFun := fun F => ⟨F.val,(iff_zero_of_either F.val h c d hb reg).mpr F.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
