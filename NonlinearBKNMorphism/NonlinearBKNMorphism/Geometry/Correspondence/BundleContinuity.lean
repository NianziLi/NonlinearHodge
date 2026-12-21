import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Correspondence.LocalTraces
import NonlinearBKNMorphism.Analysis.Bochner.GreenEnergy

/-!
# Continuity from the real connection and the two Higgs fields

The rotation of the base tangent is lifted using an actual product patch,
then projected horizontally. For the Higgs field alone we subtract the
vertical projections before and after a shift by its (1,0) part.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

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

open MeasureTheory Coupling Transgression

open Bundle Filter TopologicalSpace
open scoped Topology
open NzLean.DifferentialGeometry.Definition216
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections SmoothMorphism

section Single

variable (P : ComplexFiberBundleOver B V X S Y)
    (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX X

private theorem patch_projection (p : ProductPatch P) (t : TX) (ht : t.1 ∈ p.c.source) :
    bundleD (B := B) (V := V) P.f t.1 t.2 =
      p.baseD t.1 (mfderiv IX IX p.c t.1 t.2 : B × V).1 := by
  have hf := p.forward.contMDiffAt (p.c.open_source.mem_nhds ht)
  have hg := p.backward.contMDiffAt (p.c.open_target.mem_nhds (p.c.map_source ht))
  have he : p.c.symm ∘ p.c =ᶠ[𝓝 t.1] id := by
    filter_upwards [p.c.open_source.mem_nhds ht] with y hy
    exact p.c.left_inv hy
  have h := he.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp _ (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_id] at h
  have hu : p.invD t.1 (mfderiv IX IX p.c t.1 t.2) = t.2 := DFunLike.congr_fun h t.2
  exact (congrArg (bundleD (B := B) (V := V) P.f t.1) hu.symm).trans (p.projection ht _)

/-- The rotated base tangent lifted by the original connection. -/
theorem continuous_rotated_lift :
    Continuous (fun t : TX => (⟨t.1, H.lift t.1
      (Complex.I • bundleD (B := B) (V := V) P.f t.1 t.2)⟩ : TX)) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  obtain ⟨p,hp⟩ := ProductPatch.existsAt P t.1
  let v (q : TX) := (mfderiv IX IX p.c q.1 q.2 : B × V).1
  have hv : ContinuousAt v t := by
    have h := (p.forward.contMDiffAt (p.c.open_source.mem_nhds hp)).continuousAt_tangentMap
      (x₀ := t) (by simp)
    have k := (FiberBundle.continuousAt_totalSpace (B × V) _).mp h
    have e : ContinuousAt (fun q : TX => (mfderiv IX IX p.c q.1 q.2 : B × V)) t := by
      simpa only [trivializationAt_model_space_apply] using! k.2
    exact e.fst
  let u (q : TX) := p.horizontal q.1 (Complex.I • v q)
  have hu : ContinuousAt (fun q : TX => (⟨q.1,u q⟩ : TX)) t := by
    let b := Module.finBasis ℝ B
    let L (q : TX) := (chartD B V t.1 q.1).comp (p.horizontal q.1)
    have hL (w : B) : ContinuousAt (fun q : TX => L q w) t :=
      (p.smoothInvD hp (w,0)).continuousAt.comp hπ
    apply (Bochner.continuousAt_tangent_iff hπ).mpr
    have e (q : TX) : chartD B V t.1 q.1 (u q) =
        ∑ i, b.repr (Complex.I • v q) i • L q (b i) := by
      simpa only [map_sum, map_smul] using!
        (congrArg (L q) (b.sum_repr (Complex.I • v q))).symm
    simp only [e]
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    exact ((b.coord i).continuous_of_finiteDimensional.continuousAt.comp
      ((continuousAt_const (y := Complex.I)).smul hv)).smul (hL _)
  have hw : ContinuousAt (fun q : TX => (⟨q.1, (verticalPart P H q.1 (u q)).val⟩ : TX)) t :=
    H.smooth.continuous.continuousAt.comp hu
  rw [Bochner.continuousAt_tangent_iff hπ] at hu hw ⊢
  apply (hu.sub hw).congr_of_eventuallyEq
  filter_upwards [hπ.preimage_mem_nhds (p.c.open_source.mem_nhds hp)] with q hq
  have hd : bundleD (B := B) (V := V) P.f q.1 (u q) =
      Complex.I • bundleD (B := B) (V := V) P.f q.1 q.2 := by
    exact (p.projection hq (Complex.I • v q, 0)).trans
      ((map_smul (p.baseD q.1) Complex.I (v q)).trans
        (congrArg (Complex.I • ·) (patch_projection P p q hq).symm))
  change _ = chartD B V t.1 q.1 (u q) - chartD B V t.1 q.1
    (u q - H.lift q.1 (bundleD (B := B) (V := V) P.f q.1 (u q)))
  rw [hd, map_sub, sub_sub_cancel]

theorem continuous_inducedJ :
    Continuous (fun t : TX => (⟨t.1, (inducedJ P H).J t.1 t.2⟩ : TX)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  have hv := Bochner.continuousAt_verticalJ P (a := fun q : TX => q.1)
    (r := fun q => verticalPart P H q.1 q.2) (t := t) H.smooth.continuous.continuousAt
  have hh := (continuous_rotated_lift P H).continuousAt (x := t)
  rw [Bochner.continuousAt_tangent_iff hπ] at hv hh ⊢
  simp only [inducedJ, splitJ_apply, map_add]
  exact hv.add hh

private theorem zero_conjugate : SmoothConjugateField P 0 := by
  intro a x _
  constructor
  · change SmoothTangentAt B V (fun y => (0 : RealT B V y)) x
    unfold SmoothTangentAt
    simp only [map_zero]
    exact contMDiffAt_const
  · change SmoothTangentAt B V (fun y => (0 : RealT B V y)) x
    unfold SmoothTangentAt
    simp only [map_zero]
    exact contMDiffAt_const

include H in
/-- Subtract the vertical projections for H and H + θ. Both are smooth
by the real connection construction, independently of any morphism. -/
theorem continuous_realHiggs :
    Continuous (fun t : TX => (⟨t.1, ((realHiggs P θ).theta t.1
      (bundleD (B := B) (V := V) P.f t.1 t.2)).val⟩ : TX)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  have h := H.smooth.continuous.continuousAt (x := t)
  have h' := (totalConnection P H θ 0 (zero_conjugate P)).smooth.continuous.continuousAt (x := t)
  rw [Bochner.continuousAt_tangent_iff hπ] at h h' ⊢
  refine (h.sub h').congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  let b := bundleD (B := B) (V := V) P.f q.1 q.2
  let w := ((realHiggs P θ).theta q.1 b).val
  change chartD B V t.1 q.1 w = chartD B V t.1 q.1 (q.2 - H.lift q.1 b) -
    chartD B V t.1 q.1 (q.2 - (H.lift q.1 b + (w + 0)))
  rw [add_zero, ← map_sub]
  congr 1
  abel

theorem bundle_continuousData (hθ : SmoothConjugateField P θbar)
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    (hΩ : ContinuousForm (B × V) Ω) :
    ContinuousData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hθ) Ω :=
  ⟨continuous_inducedJ P H, (totalConnection P H θ θbar hθ).smooth.continuous,
    continuous_realHiggs P H θ, hΩ⟩

end Single

/-- Real differentiability of the transition maps of the given complex atlas. -/
theorem realBaseManifold (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] (S : Type w) [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S] : IsManifold 𝓘(ℝ,B) 1 S := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,B)) he he').1
  exact ContDiffOn.restrict_scalars ℝ h

/-- The base form is evaluated on the real tangent bundle of the
complex atlas. -/
def ContinuousBaseForm (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] {S : Type w} [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) : Prop :=
  letI := realBaseManifold B S
  ContinuousForm B (M := S) ζ

def Hermitian.fundamentalForm {A : Type*} [AddCommGroup A] [Module ℝ A] {J : A →ₗ[ℝ] A}
    (h : Hermitian A J) : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (h.form v w).im)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (g₁ : FiberwiseKahlerMetric P) (g₂ : FiberwiseKahlerMetric Q)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
    (hθ : SmoothConjugateField P θbar) (hη : SmoothConjugateField Q ηbar)
    (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hθ
local notation "D₂" => shiftedHorizontal Q G η ηbar hη
local notation "m₀" => bundleMetric H g₁ g₂ h

variable (cs : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (c₁ : ContinuousForm (B × V) ω₁) (c₂ : ContinuousForm (B × W) ω₂)
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}

include cs in
/-- The fundamental form of the Hermitian metric determines its real
part by rotation in the second slot. -/
theorem continuous_sourceMetric :
    ContinuousForm (B × V) (fun x => (h x).realPart) := by
  let T := fun z : X => RealT B V z
  let D := B × V
  let diag := (FiberBundle.Prod.isInducing_diag D T D T).continuous
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have e := cs.eval (p := fun q : TotalSpace (D × D) (T ×ᵇ T) => q.1)
    (v := fun q => q.2.1) (w := fun q => (inducedJ P H).J q.1 q.2.2) (x := t)
    diag.fst.continuousAt ((continuous_inducedJ P H).comp diag.snd).continuousAt
  refine e.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  change ((h q.1).form q.2.1 q.2.2).re =
    ((h q.1).form q.2.1 ((inducedJ P H).J q.1 q.2.2)).im
  rw [(h q.1).linear_I]
  simp

include cs c₁ c₂ in
/-- The original bundle data imply regularity for every smooth fiberwise
holomorphic map. There is no Higgs or flat equation in this assertion. -/
theorem bundle_regularTraces
    (p : FactorData I₁ T₁ D₁ (fiberHermitian P g₁) (Bochner.verticalModel g₁) ω₁ ζ₁ L)
    (q : FactorData I₂ T₂ D₂ (fiberHermitian Q g₂) (Bochner.verticalModel g₂) ω₂ ζ₂ M)
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousBaseForm B (fun z => ζ₁ z + ζ₂ z))
    (f : SmoothMorphism P Q) (hf : f.FiberwiseHolomorphic) :
    f.RegularTraces hf I₂ T₁ T₂ D₁ D₂ m₀ ω₁ ω₂ ζ₁ ζ₂ := by
  let _ := realBaseManifold B S
  exact f.regularTraces_of_continuous (metric := m₀) hf p q (continuous_sourceMetric H h cs)
    (bundle_continuousData P H θ θbar hθ c₁)
    (bundle_continuousData Q G η ηbar hη c₂) hz cz

variable
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {σ : Measure S} {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {g : Bochner.Balanced atlas a}
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {N : Type*} [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]

include cs c₁ c₂ in
/-- Theorem 1.12. Only continuity of the three original forms and the
basic correction is used for the scalar degree integrals. -/
theorem bundle_factor_correspondence
    (p : FactorData I₁ T₁ D₁ (fiberHermitian P g₁) (Bochner.verticalModel g₁) ω₁ ζ₁ L)
    (q : FactorData I₂ T₂ D₂ (fiberHermitian Q g₂) (Bochner.verticalModel g₂) ω₂ ζ₂ M)
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousBaseForm B (fun z => ζ₁ z + ζ₂ z))
    (hn : 0 < sourceDim B V)
    (f : SmoothMorphism P Q) (hf : f.FiberwiseHolomorphic)
    (T : f.IsFlat D₁ D₂ → ∃ (β : Bochner.Primitive g)
      (v : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators I₂ T₁ T₂ D₁ D₂ m₀ hf b) β), v.Harmonic) :
    (f.IsFlat D₁ D₂ → f.metricDegree I₂ T₁ T₂ D₁ D₂ m₀ hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      f.IsHiggs I₁ I₂ T₁ T₂) ∧
    (f.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ f.metricDegree I₂ T₁ T₂ D₁ D₂ m₀ hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (f.IsFlat D₁ D₂ ↔ f.metricDegree I₂ T₁ T₂ D₁ D₂ m₀ hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  exact f.factor_correspondence (metric := m₀) hf p q μ b hn
    (fun _ => bundle_regularTraces H G g₁ g₂ h θ η θbar ηbar hθ hη ω₁ ω₂
      cs c₁ c₂ p q hz cz f hf) T

/-- Theorem 1.13 with the regularity arguments uniform in the morphism.
The two directions preserve the original smooth map. -/
def continuousBundleDegreeZeroEquiv
    (hs : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))
    (ha : ContinuousForm (B × V) ω₁) (hd : ContinuousForm (B × W) ω₂)
    (p : FactorData I₁ T₁ D₁ (fiberHermitian P g₁) (Bochner.verticalModel g₁) ω₁ 0 L)
    (q : FactorData I₂ T₂ D₂ (fiberHermitian Q g₂) (Bochner.verticalModel g₂) ω₂ 0 M)
    (hn : 0 < sourceDim B V)
    (T : ∀ f : SmoothMorphism P Q, ∀ t : f.FiberwiseHolomorphic, f.IsFlat D₁ D₂ →
      ∃ (β : Bochner.Primitive g) (v : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators I₂ T₁ T₂ D₁ D₂ m₀ t b) β), v.Harmonic) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat D₁ D₂} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero I₂ T₁ T₂ D₁ D₂ m₀ ω₁ ω₂ μ} :=
  continuousFactorDegreeZeroEquiv (metric := m₀) μ b (continuous_sourceMetric H h hs)
    (bundle_continuousData P H θ θbar hθ ha) (bundle_continuousData Q G η ηbar hη hd) p q hn T

end
end NonlinearBKNMorphism.Graphs
