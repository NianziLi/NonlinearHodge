import NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance
import NonlinearBKNMorphism.Geometry.Correspondence.BundleHodge

/-!
# BKN energy and section criteria for a Hermitian base

Construct the real metric, its measure and its balanced atlas from a
positive smooth (1,1)-form on the base. Only the correspondence uses
closedness. All unitary frames are pointwise choices.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Set MeasureTheory TopologicalSpace Coupling
open scoped Manifold Topology ContDiff

universe u v w z

section Base

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]

/-- The canonical complex structure on the real tangent spaces. -/
def baseComplex (B S : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S] :
    Subfibrations.AlmostComplex B S where
  J _ := (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ
  sq _ v := by
    change Complex.I • (Complex.I • (show B from v)) = -(show B from v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The real part is g(u,v) = Ω(u,Jv). -/
def baseMetric (h : Subfibrations.Hermitian (baseComplex B S) Ω) : MetricTensor B S where
  form s := (Graphs.Hamiltonian.bilinear (Global.val Ω s)).compl₁₂ LinearMap.id
    ((Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ)
  symm s v w := by
    have ht := h.2.1 s v ((baseComplex B S).J s w)
    let M := Graphs.Hamiltonian.bilinear (Global.val Ω s)
    change M (Complex.I • v) (Complex.I • Complex.I • w) = M v (Complex.I • w) at ht
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at ht
    change M v (Complex.I • w) = M w (Complex.I • v)
    exact ht.symm.trans (by
      change -(Global.val Ω s ![Complex.I • v,w]) = Global.val Ω s ![w,Complex.I • v]
      rw [swap_two, neg_neg])
  pos s v hv := h.2.2 ⟨s,v⟩ hv
  regular s p q hp hq := by
    have hc := Graphs.continuousForm_of_smooth (E := B) (X := S) (Ω := Ω) h.1
    exact Graphs.ContinuousForm.eval hc (p := id) (v := fun y => p y) (w := fun y => Complex.I • q y) hp
      (MetricTensor.continuousAt_smul s Complex.I q hq)

theorem baseMetric_form (s : S) (u v : B) :
    (baseMetric Ω hΩ).form s (Complex.I • u) v = Global.val Ω s ![u,v] :=
  hΩ.2.1 s u v

theorem baseMetric_kahler {d : ℕ} (b : Module.Basis (Fin d) ℝ B)
    (hd : Subfibrations.ClosedTwo Ω) : (baseMetric Ω hΩ).IsKahler b :=
  MetricTensor.IsKahler.of_form _ b Ω hΩ.1 hd (baseMetric_form Ω hΩ)

/-- Orthonormality in the induced real metric, tested directly using Ω. -/
def Unitary {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) : Prop :=
  ∀ s i j, Global.val Ω s ![realFrame (fr s) i, Complex.I • realFrame (fr s) j] =
    if i = j then 1 else 0

end Base

section Applications

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  (fr : S → Module.Basis (Fin n) ℂ B)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hunit : Unitary Ω fr) (hn : 0 < n)

open Graphs.Hamiltonian

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) n
local notation "W" => (fun x => bilinear (Global.val ωX x))

include hunit hn in
/-- Corollary 3.3 for Hermitian forms and the quotient-defined operators.
No volume, chart data or regularity of the integrands are assumed. -/
theorem hermitianBKNEnergy (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) - (∫ s, dbarOpSq g u D (fr s) s ∂vol) =
      (n : ℝ) * (degree vol fr (sectionForm u W) - degree vol fr (horizontalForm u H W)) :=
  metricBKNEnergy g u H W fr (baseMetric Ω hΩ) hunit hn A D hA hD hW
    (Graphs.continuousForm_of_smooth hc)

include hunit hn in
/-- The energy equality, degree obstruction and quantitative lower bound
of Theorem 3.12 for the same Hermitian base. -/
theorem hermitian_degree_obstruction (D : QuotientDbar P) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX)
    (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialSq g u H (fr s) s ∂vol) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂vol) =
      (n : ℝ) * degree vol fr (sectionForm u W) ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      0 ≤ degree vol fr (sectionForm u W) ∧
      (degree vol fr (sectionForm u W) = 0 ↔
        IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      κ / n * (vol).real Set.univ ≤ degree vol fr (sectionForm u W) :=
  metric_degree_obstruction g u H W fr (baseMetric Ω hΩ) hunit hn D hD hW
    (Graphs.continuousForm_of_smooth hc) hu

open Global
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [ConnectedSpace Y]
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

include hunit hn in
/-- Corollary 4.19 using the genuine balanced volume atlas of the Kähler
base. ModelChanges concerns the chosen tangent representatives of the
Hamiltonian observables. The construction supplies both the volume and
the divergence identity on its charts. -/
theorem kahler_section_correspondence
    (hd : Subfibrations.ClosedTwo Ω)
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (b : ModelChanges ((baseMetric Ω hΩ).atlas (Module.finBasis ℝ B) n))
    (reg : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 (obs c))
    (par : ∀ x, ParallelAt c x)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ degree vol fr
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  have hk := baseMetric_kahler Ω hΩ (Module.finBasis ℝ B) hd
  have fc := (baseMetric Ω hΩ).frameCharts (Module.finBasis ℝ B) (fr := fr) hunit hk
  exact bundle_hodge c hs fc b reg par ωX ind hf hg smooth closed hm ham A D hA hD hn

end Applications

end NonlinearBKNMorphism.Bochner
