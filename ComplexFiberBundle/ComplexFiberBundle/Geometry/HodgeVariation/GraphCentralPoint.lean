import ComplexFiberBundle.Geometry.HodgeVariation.GraphActualTest
import ComplexFiberBundle.Geometry.HodgeVariation.GraphHiggsEvaluation
import ComplexFiberBundle.Geometry.PeriodMaps.CurveCentralAction

/-! The central test is an actual degree-zero Higgs section with the
specified graph coordinates. The graph chart also represents arbitrary
holomorphic momentum germs uniquely. -/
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

open TConnection ZeroHiggs ScalarHiggs
open ComplexFiberBundle.Geometry.PeriodMaps
namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem field_unique (p : S → PeriodCharts.D k)
    (hp : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) p y) :
    ∃! u, m.field r hr u =ᶠ[𝓝 r] p := by
  obtain ⟨u,h⟩ := m.field_surj r hr p hp
  exact ⟨u,h,fun _ h' => m.field_inj r hr (h'.trans h.symm)⟩

variable [RegularSpace X]
variable [T2Space X] [FiniteDimensional ℂ D]
    [IsManifold 𝓘(ℂ,D) 1 X]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

def CentralAt (z : Two k) : Prop :=
  ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U)
      (w : Omega D E f (preOpen hf.continuous U)),
    LineConnection hf 0 (expTransitions D a) α ∧ Nonempty (Resolves hf 0 a α c) ∧
    (∀ i : a.I, Omega.res (V := preOpen hf.continuous U ⊓ a.patch i)
      inf_le_left w = α i) ∧
    let r : U := ⟨s.val,hu⟩
    let F := periodsEquiv hf family surj dim U w
    (m.flatVector r hs c =ᶠ[𝓝 s.val] fun y => numer (m.π y) 0 z) ∧
    (m.lineVector r hs surj dim a =ᶠ[𝓝 s.val] fun _ => z.1) ∧
    (m.field s.val hs (F.val r) =ᶠ[𝓝 s.val] fun _ => z.2) ∧
    m.higgsPoint s.val hs surj dim
      (higgsValue hf family surj dim (ofCocycle hf family surj dim a w) r) =
      Quotient.mk (dolSetoid (m.π s.val)) z

theorem central_at (z : Two k) : m.CentralAt s hs surj dim z := by
  obtain ⟨U,hu,j,a,α,c,hα,⟨P⟩,hv,hb⟩ := m.actual s hs surj dim 0 z
  have hc : TConnection.Compatible hf 0 a α := (exp_operator_iff hf a α).mp hα
  obtain ⟨w,hw,_⟩ := (glue_unique hf a α).mp ((compatible_zero hf).mp hc)
  let r : U := ⟨s.val,hu⟩
  let F := periodsEquiv hf family surj dim U w
  let b := bOfCocycle hf family surj dim a
  have hf' : m.field s.val hs (F.val r) =ᶠ[𝓝 s.val] fun _ => z.2 := by
    let e := (eta_iso E (productsOfCurve family)).onOpen U
    have h₁ : e (TConnection.flatClass hf family c) = -(forgetKernel hf family U F) :=
      (congrArg e (zero_flatClass hf family surj dim P w hw)).trans
        ((map_neg e (inclusion hf family U F)).trans
          (congrArg Neg.neg (e.apply_symm_apply (forgetKernel hf family U F))))
    let L := m.m.v s.val (m.sub hs)
    have h₂ : L ((e (TConnection.flatClass hf family c)).val r) =
        -(L (F.val r).val) := by rw [h₁];exact map_neg L _
    filter_upwards [hv,entries_neg (L (F.val r).val)] with y he hy
    change groupPair m.e (entries (L ((e (TConnection.flatClass hf family c)).val r)) y) =
      numer (m.π y) 0 z at he
    rw [h₂,hy] at he
    have h₃ := congrArg Prod.fst he
    change -(m.vector s.val hs (F.val r).val y).1 = (numer (m.π y) 0 z).1 at h₃
    simp only [numer,incl,Prod.fst_sub,zero_sub,neg_inj] at h₃
    rw [field,h₃,inv_smul_smul₀ scale_ne]
  refine ⟨U,hu,j,a,α,c,w,hα,⟨P⟩,hw,hv,hb,hf',?_⟩
  have hval : higgsValue hf family surj dim (ofCocycle hf family surj dim a w) r =
      (F.val r,Exp hf family surj dim s.val (b.val r)) := by
    rw [ofCocycle_eq,higgsValue,onSections,Equiv.apply_symm_apply]
    rfl
  have hb' : m.abel s.val hs (b.val r) s.val = z.1 := hb.self_of_nhds
  rw [hval,m.higgsPoint_exp s.val hs surj dim,hb',hf'.self_of_nhds]
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
