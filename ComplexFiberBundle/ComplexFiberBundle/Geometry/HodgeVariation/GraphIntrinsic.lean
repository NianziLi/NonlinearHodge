import ComplexFiberBundle.Geometry.HodgeVariation.GraphOverlapPeriod
import ComplexFiberBundle.Geometry.HodgeVariation.GraphOverlapJ
import ComplexFiberBundle.Geometry.HodgeVariation.DeckPairingSign
import ComplexFiberBundle.Geometry.HodgeVariation.ComplexFrameProjection

/-! The two actual polarizations have the same sign after transition,
since both make the same complex structure positive. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)

open NzLean.HolomorphicConnections.PolygonEdgePresentation
open Automorphic

private def UpToSign (f g : R → R → ℝ) : Prop :=
  (∀ x y, f x y = g x y) ∨ (∀ x y, f x y = -g x y)

private theorem UpToSign.trans {f g h : R → R → ℝ}
    (h₁ : UpToSign f g) (h₂ : UpToSign g h) : UpToSign f h := by
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact Or.inl fun x y => (h₁ x y).trans (h₂ x y)
  · exact Or.inr fun x y => (h₁ x y).trans (h₂ x y)
  · exact Or.inr fun x y => by rw [h₁,h₂]
  · exact Or.inl fun x y => by rw [h₁,h₂,neg_neg]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [ConnectedSpace (CurveFiber f s)]
    (L : HolomorphicComparison.{0,0,0} f)
    {U Γ V Λ : Type} [TopologicalSpace U] [Group Γ] [MulAction Γ U] [SimplyConnectedSpace U]
    [TopologicalSpace V] [Group Λ] [MulAction Λ V] [SimplyConnectedSpace V]
    (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
    (N : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Λ)
    (u : Fin (k+k) → Γ → ℝ) (v : Fin (k+k) → Λ → ℝ)
    (Q Q' : RealForm k)

include L in
theorem overlap_cup (hm : m.IsCupForm M u Q) (hn : n.IsCupForm N v Q')
    (hp : m.SurfacePeriods s hs U Γ u) (hq : n.SurfacePeriods s ht V Λ v)
    (ha : Polarized.Compatible Q (m.rePart s) (m.imPart s))
    (hb : Polarized.Compatible Q' (n.rePart s) (n.imPart s)) :
    ∀ x y, Q' (m.overlap n s hs ht x) (m.overlap n s hs ht y) = Q x y := by
  let _ := localPath family s
  let T := m.overlap n s hs ht
  let F := realPair (CupPairing.edgeGen M) (realSum m.e u)
  let G := realPair (CupPairing.edgeGen N) (realSum n.e v)
  obtain ⟨P,ho,H⟩ := m.periods_realClass s hs L M u hp
  obtain ⟨P',ho',H'⟩ := n.periods_realClass s ht L N v hq
  have e : UpToSign (fun x y => F x y) (fun x y => G (T x) (T y)) := by
    have hc (x y : R) :
        CupPairing.S N (P'.period (m.realClass s hs L x)) (P'.period (m.realClass s hs L y)) =
          ((G (T x) (T y) : ℝ) : ℂ) := by
      rw [← m.realClass_trans n s hs ht L x,← m.realClass_trans n s hs ht L y]
      exact H' _ _
    rcases CupPairing.deck_pairing_sign P P' M N ho ho' with h|h
    · left
      intro x y
      exact Complex.ofReal_injective ((H x y).symm.trans ((h _ _).trans (hc x y)))
    · right
      intro x y
      apply Complex.ofReal_injective
      rw [Complex.ofReal_neg]
      exact (H x y).symm.trans ((h _ _).trans (congrArg Neg.neg (hc x y)))
  have e₁ : UpToSign (fun x y => Q x y) (fun x y => F x y) := by
    rcases hm with h|h
    · left; rw [h]; exact fun _ _ => rfl
    · right; rw [h]; exact fun _ _ => rfl
  have e₂ : UpToSign (fun x y => G (T x) (T y)) (fun x y => Q' (T x) (T y)) := by
    rcases hn with h|h
    · left; rw [h]; exact fun _ _ => rfl
    · right; rw [h]; exact fun _ _ => (neg_neg _).symm
  rcases (e₁.trans e).trans e₂ with h|h
  · exact fun x y => (h x y).symm
  intro x y
  by_cases hy : y = 0
  · simp [hy]
  have hx := ha.pos y hy
  have hy' := hb.pos (T y) (fun h => hy (T.injective (h.trans (map_zero T).symm)))
  have hj : T (Polarized.J (m.rePart s) (m.imPart s) y) =
      Polarized.J (n.rePart s) (n.imPart s) (T y) := m.trans_J n s hs ht y
  change ∀ x y, Q x y = -Q' (T x) (T y) at h
  rw [h,hj] at hx
  exact (not_lt_of_ge (neg_nonpos.mpr hy'.le) hx).elim
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)


theorem frame_real (T : R ≃L[ℝ] R) (x : R) :
    logFrame T (ofReal x) = ofReal (T x) := by
  have h (a : R) : complexCotangentEquiv.symm (ofReal a) = Polarized.join a 0 := by
    change (fromComplex _,fromComplex _) = _
    simp [ofReal,fromComplex,Polarized.join]
    rfl
  apply complexCotangentEquiv.symm.injective
  rw [logFrame_apply,h,h,re_join,im_join,map_zero]

theorem singular_log_trans (T : R ≃L[ℝ] R) (h : ∀ x, T x = m.realTrans n s hs ht x)
    (v : Two k) :
    n.singular s ht (logFrame T v) = m.singular s hs v := by
  let x : R := ((fun i => (v.1 i).re),(fun i => (v.2 i).re))
  let y : R := ((fun i => (v.1 i).im),(fun i => (v.2 i).im))
  have e : v = ofReal x + Complex.I • ofReal y := by
    apply Prod.ext <;> funext i <;> apply Complex.ext <;> simp [ofReal,x,y]
  rw [e,map_add,logFrame_smul,frame_real,frame_real,h,h,
    map_add,map_smul,m.singular_real_trans n s hs ht,
    m.singular_real_trans n s hs ht,map_add,map_smul]

variable [ConnectedSpace (CurveFiber f s)]

theorem singular_overlap (v : Two k) :
    n.singular s ht (logFrame (m.overlap n s hs ht) v) = m.singular s hs v :=
  m.singular_log_trans n s hs ht _ (fun _ => rfl) v

theorem overlap_vector (v : holomorphic E (productsOfCurve family) s) :
    logFrame (m.overlap n s hs ht) (m.vector s hs v s) = n.vector s ht v s := by
  apply (n.singular_bijective s ht).1
  rw [m.singular_overlap,n.singular_value,m.singular_value]

theorem overlap_flat (L : HolomorphicComparison.{0,0,0} f) (v : Two k) :
    n.flatPoint s ht L (logFrame (m.overlap n s hs ht) v) = m.flatPoint s hs L v := by
  rw [flatPoint,flatPoint,m.singular_overlap]

theorem overlap_integer (v : Two k) :
    (∃ b : IntPair k, logFrame (m.overlap n s hs ht) v = intCoords b) ↔
      ∃ b : IntPair k, v = intCoords b := by
  exact (n.singular_lattice s ht _).symm.trans
    ((iff_of_eq (congrArg (fun x => FlatPeriods.reduce x = FlatPeriods.reduce 0)
      (m.singular_overlap n s hs ht v))).trans (m.singular_lattice s hs v))

theorem overlap_near :
    ∀ᶠ y in 𝓝 s, ∀ h : y ∈ m.dom, ∀ h' : y ∈ n.dom,
      ∀ v, n.singular y h' (logFrame (m.overlap n s hs ht) v) = m.singular y h v := by
  filter_upwards [m.realTrans_near n s hs ht] with y hy h h' v
  apply m.singular_log_trans n y h h'
  rw [hy h h']
  exact fun _ => rfl
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! Compatibility of the point obtained from an actual relative
degree-zero line and Higgs field in two different charts. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)


variable [ConnectedSpace (CurveFiber f s)] (L : HolomorphicComparison.{0,0,0} f)

def dolTransition : Quotient (dolSetoid (m.π s)) ≃ Quotient (dolSetoid (n.π s)) :=
  (m.flatDol s hs L).symm.trans (n.flatDol s ht L)

theorem dolTransition_apply (v : Two k) :
    m.dolTransition n s hs ht L (Quotient.mk (dolSetoid (m.π s)) v) =
      Quotient.mk (dolSetoid (n.π s))
        (dolFrame (m.rePart s) (m.imPart s) (n.rePart s) (n.imPart s) (m.overlap n s hs ht) v) := by
  obtain ⟨z,rfl⟩ := (logToDol_bijective (m.π s) (m.unit s hs)).2 v
  have h := logToDol_change (m.imPart s) (n.imPart s) (m.overlap n s hs ht)
    (m.π s) (n.π s) (m.im_val s hs).symm (n.im_val s ht).symm z
  rw [rePart,rePart,h,← m.flatDol_apply s hs L,← n.flatDol_apply s ht L,
    dolTransition,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact congrArg (n.flatDol s ht L) (m.overlap_flat n s hs ht L z).symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem dol_trans (b : fiberQuotient hf family s)
    (w : ↥(hodgeKernel E D hf (productsOfCurve family) s)) :
    dolFrame (m.rePart s) (m.imPart s) (n.rePart s) (n.imPart s) (m.overlap n s hs ht)
      (m.abel s hs b s,m.field s hs w s) = (n.abel s ht b s,n.field s ht w s) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have e := m.overlap_vector n s hs ht w.val
  rw [(m.incl_eq s hs w).self_of_nhds,(n.incl_eq s ht w).self_of_nhds] at e
  rw [(m.projection s hs v).self_of_nhds,(n.projection s ht v).self_of_nhds,
    ← m.overlap_vector n s hs ht v]
  exact dolFrame_proj_incl _ _ _ _ (m.overlap n s hs ht) _ _ rfl (m.im_val s hs)
    rfl (n.im_val s ht) (m.trans_J n s hs ht) _ _ _ e

variable [RegularSpace X] [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

theorem dolTransition_higgs (x : HiggsGerm hf family s) :
    m.dolTransition n s hs ht L (m.higgsPoint s hs surj dim x) =
      n.higgsPoint s ht surj dim x := by
  obtain ⟨w,c⟩ := x
  obtain ⟨b,rfl⟩ := (period_exact hf family surj dim s).2.2 c
  rw [m.higgsPoint_exp,n.higgsPoint_exp,m.dolTransition_apply,m.dol_trans]

theorem flatDol_independent (x : HiggsGerm hf family s) :
    (m.flatDol s hs L).symm (m.higgsPoint s hs surj dim x) =
      (n.flatDol s ht L).symm (n.higgsPoint s ht surj dim x) := by
  apply (n.flatDol s ht L).injective
  rw [Equiv.apply_symm_apply]
  exact m.dolTransition_higgs n s hs ht L surj dim x
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

/-! Intrinsic Higgs points as values of actual analytic Higgs germs.
One arbitrary period chart suffices to test their equality. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

variable (s : S)

def valueRel : Setoid (HiggsGerm hf family s) where
  r x y := ∀ {k : ℕ} (m : LocalGraph hf family k) (hs : s ∈ m.dom),
    m.higgsPoint s hs surj dim x = m.higgsPoint s hs surj dim y
  iseqv := ⟨fun _ _ _ _ => rfl,fun h _ m hs => (h m hs).symm,
    fun h g _ m hs => (h m hs).trans (g m hs)⟩

abbrev HiggsValueSpace := Quotient (valueRel (hf := hf) (family := family) surj dim s)

def germValue : HiggsGerm hf family s → HiggsValueSpace (hf := hf) (family := family) surj dim s :=
  Quotient.mk _

namespace LocalGraph
variable (m : LocalGraph hf family k) (hs : s ∈ m.dom) [ConnectedSpace (CurveFiber f s)]
    (L : HolomorphicComparison.{0,0,0} f) {g : ℕ} (hg : HasGenus (CurveFiber f s) g)

include hg L in
theorem germValue_eq (x y : HiggsGerm hf family s) :
    germValue surj dim s x = germValue surj dim s y ↔
      m.higgsPoint s hs surj dim x = m.higgsPoint s hs surj dim y := by
  constructor
  · intro h
    exact (Quotient.exact h) m hs
  · intro h
    apply Quotient.sound
    intro j n hn
    have he := (n.block_genus s hn hg).trans (m.block_genus s hs hg).symm
    subst j
    rw [← m.dolTransition_higgs n s hs hn L surj dim,
      ← m.dolTransition_higgs n s hs hn L surj dim y,h]

def flatValue :
    HiggsValueSpace (hf := hf) (family := family) surj dim s → FlatFiber f s :=
  Quotient.lift (fun x => (m.flatDol s hs L).symm (m.higgsPoint s hs surj dim x))
    (fun _ _ h => congrArg _ (h m hs))

include hg in
theorem flatValue_bijective : Function.Bijective (flatValue surj dim s m hs L) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        exact (germValue_eq surj dim s m hs L hg x y).mpr
          ((m.flatDol s hs L).symm.injective h)
  · intro a
    obtain ⟨x,hx⟩ := m.higgsPoint_surjective s hs surj dim (m.flatDol s hs L a)
    refine ⟨germValue surj dim s x,?_⟩
    change (m.flatDol s hs L).symm (m.higgsPoint s hs surj dim x) = _
    rw [hx,Equiv.symm_apply_apply]

include m hs hg in
theorem global_point :
    ∃ F : HiggsValueSpace (hf := hf) (family := family) surj dim s ≃ FlatFiber f s,
      ∀ {j : ℕ} (n : LocalGraph hf family j) (hn : s ∈ n.dom) (x : HiggsGerm hf family s),
      n.flatDol s hn L (F (germValue surj dim s x)) = n.higgsPoint s hn surj dim x := by
  refine ⟨Equiv.ofBijective _ (flatValue_bijective surj dim s m hs L hg),?_⟩
  intro j n hn x
  have he := (n.block_genus s hn hg).trans (m.block_genus s hs hg).symm
  subst j
  exact m.dolTransition_higgs n s hs hn L surj dim x
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
