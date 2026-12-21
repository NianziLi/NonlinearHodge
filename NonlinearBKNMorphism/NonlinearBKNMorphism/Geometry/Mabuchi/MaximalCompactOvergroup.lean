import NonlinearBKNMorphism.Geometry.Mabuchi.CompactExtensionTransport
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Identity-component chart calculations use the same open-subgroup
argument as ConnectedCartanFactors. Only properness and surjectivity
of the restricted quotient are needed for maximality. -/
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups
namespace CompactExtensions
open CartanFactors

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

section OpenCharts
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- The restricted charts keep the same tangent coordinates. -/
private lemma codiff {W : Type*} [TopologicalSpace W] {I : ModelWithCorners ℂ E W}
    {P : Type*} [TopologicalSpace P] [ChartedSpace W P]
    (U : TopologicalSpace.Opens N) (f : P → U) (x : P) :
    MDifferentiableAt I 𝓘(ℂ,F) (Subtype.val ∘ f) x ↔
      MDifferentiableAt I 𝓘(ℂ,F) f x := by
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f _ _

private lemma targetTangent (U : TopologicalSpace.Opens N) (f : M → U) (x : M) :
    chartD E F (Subtype.val ∘ f) x = chartD E F f x := by
  unfold chartD mfderiv
  by_cases h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x
  · rw [ite_eq_left h, ite_eq_left ((codiff (I := 𝓘(ℂ,E)) U f x).mpr h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt (codiff (I := 𝓘(ℂ,E)) U f x).mp h)]
    rfl

private lemma restTangent [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N]
    (V : TopologicalSpace.Opens M) (f : M → N) (x : V) :
    chartD E F (f ∘ Subtype.val) x = chartD E F f x.val := by
  have hmd : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x.val ↔
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (f ∘ Subtype.val) x :=
    differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ _
  have he : writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x.val f =ᶠ[𝓝 (chartAt E x.val x.val)]
      writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x (f ∘ Subtype.val) :=
    (V.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)).fun_comp
      (chartAt F (f x.val) ∘ f)
  have hd := (he.filter_mono (nhdsWithin_le_nhds (s := range 𝓘(ℂ,E)))).fderivWithin_eq
      (𝕜 := ℂ) he.eq_of_nhds
  unfold chartD mfderiv
  by_cases h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x.val
  · rw [ite_eq_left h,ite_eq_left (hmd.mp h)]
    change fderivWithin ℂ _ _ _ = fderivWithin ℂ _ _ _
    exact hd.symm
  · rw [ite_eq_right h,ite_eq_right (mt hmd.mpr h)]
    rfl

private lemma inDiff (V : TopologicalSpace.Opens M) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (Subtype.val : V → M) :=
  (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero

end OpenCharts

section OpenFactor
variable [IsManifold 𝓘(ℂ,F) ∞ S]

/-- On any open subgroup the entire derived series can be computed using
the ambient bracket in the same identity chart. -/
private theorem restrictFactor (H : Subgroup S) (op : IsOpen (H : Set S))
    (hm : HolMul F S)
    (hi : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,F) (fun s : S => s⁻¹)) (hs : Semisimple F S) :
    let U : TopologicalSpace.Opens S := ⟨H,op⟩
    letI : ChartedSpace F H := U.instChartedSpace
    IsManifold 𝓘(ℂ,F) ∞ H ∧ HolMul F H ∧
    MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,F) (fun s : H => s⁻¹) ∧ Semisimple F H := by
  let U : TopologicalSpace.Opens S := ⟨H,op⟩
  let _ : ChartedSpace F H := U.instChartedSpace
  have im : IsManifold 𝓘(ℂ,F) ∞ H := inferInstanceAs (IsManifold 𝓘(ℂ,F) ∞ U)
  have inc : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,F) (Subtype.val : H → S) := inDiff U
  refine ⟨im,?_,?_,?_⟩
  · intro x
    apply (codiff (I := 𝓘(ℂ,F).prod 𝓘(ℂ,F)) U (fun p : H × H => (p.1 * p.2 : H)) x).mp
    have p1 : MDifferentiable (𝓘(ℂ,F).prod 𝓘(ℂ,F)) 𝓘(ℂ,F) (Prod.fst : H × H → H) :=
      mdifferentiable_fst
    have p2 : MDifferentiable (𝓘(ℂ,F).prod 𝓘(ℂ,F)) 𝓘(ℂ,F) (Prod.snd : H × H → H) :=
      mdifferentiable_snd
    exact (MDifferentiable.comp hm ((inc.comp p1).prodMk (inc.comp p2))) x
  · intro x
    exact (codiff (I := 𝓘(ℂ,F)) U (Inv.inv : H → H) x).mp (hi.comp inc x)
  · have dc (g : H) : chartD F F (conjBy g) (1 : H) =
        chartD F F (conjBy g.val) (1 : S) := by
      exact (targetTangent U (conjBy g : H → H) (1 : H)).symm.trans
        (restTangent U (conjBy g.val) (1 : H))
    have eq : groupBracket F H = groupBracket F S := by
      funext X Y
      unfold groupBracket
      simp_rw [dc]
      exact DFunLike.congr_fun
        (restTangent U (fun g : S => chartD F F (conjBy g) 1 Y) (1 : H)) X
    unfold Semisimple NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn.derivedSeries derivedStep
    rw [eq]
    exact hs

end OpenFactor

/-- Proper surjective images of the torus times a group with maximal
compact extensions have maximal compact extensions. -/
theorem pushExtension
    (extend : ∀ K : Subgroup S, IsCompact (K : Set S) → ∃ D : Subgroup S, K ≤ D ∧ IsMaximalCompact D)
    (q : Torus r × S →* G) (hp : IsProperMap q) (sur : Function.Surjective q)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ L : Subgroup G, K ≤ L ∧ IsMaximalCompact L := by
  let A := K.comap q
  let B := A.map (MonoidHom.snd (Torus r) S)
  have hc : IsCompact (A : Set (Torus r × S)) := hp.isCompact_preimage hK
  have hb : IsCompact (B : Set S) := hc.image continuous_snd
  obtain ⟨D,hBD,hD⟩ := extend B hb
  let C := (phases r).prod D
  have hC : IsCompact (C : Set (Torus r × S)) := (compactPhases r).prod hD.1
  refine ⟨C.map q,?_,hC.image hp.continuous,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := sur x
    have ha : a ∈ A := hx
    exact ⟨a,⟨phase_of_compact hc ha,hBD ⟨a,ha,rfl⟩⟩,rfl⟩
  · intro M hM hCM
    let R := M.comap q
    let T := R.map (MonoidHom.snd (Torus r) S)
    have hR : IsCompact (R : Set (Torus r × S)) := hp.isCompact_preimage hM
    have hT : IsCompact (T : Set S) := hR.image continuous_snd
    have hDT : D ≤ T := by
      intro x hx
      have hm : ((1 : Torus r),x) ∈ C := ⟨(phases r).one_mem,hx⟩
      exact ⟨(1,x),hCM ⟨_,hm,rfl⟩,rfl⟩
    have hTD := hD.2 _ hT hDT
    intro x hx
    obtain ⟨a,rfl⟩ := sur x
    have ha : a ∈ R := hx
    exact ⟨a,⟨phase_of_compact hR ha,hTD ⟨a,ha,rfl⟩⟩,rfl⟩

end CompactExtensions
open CompactExtensions CartanFactors

universe u

/-- Every compact subgroup of a connected complex reductive Lie group
is contained in a maximal compact subgroup. -/
theorem maximalCompactOvergroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] (hG : IsComplexReductive E G)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ L : Subgroup G, K ≤ L ∧ IsMaximalCompact L := by
  obtain ⟨r,n,S,gs,ts,cs,ht,hs,hmfd,hmS,hiS,hss,q,hq⟩ := hG.2.2
  let _ : ContinuousMul G := ⟨hG.1.continuous⟩
  let _ : ContinuousInv G := ⟨hG.2.1.continuous⟩
  let _ : IsTopologicalGroup G := ⟨⟩
  let _ : ContinuousMul S := ⟨hmS.continuous⟩
  let _ : ContinuousInv S := ⟨hiS.continuous⟩
  let _ : IsTopologicalGroup S := ⟨⟩
  let _ : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace (Vec n) S
  let H := Subgroup.connectedComponentOfOne S
  have op : IsOpen (H : Set S) := isOpen_connectedComponent (x := (1 : S))
  have conn : ConnectedSpace H :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : S)))
  let U : TopologicalSpace.Opens S := ⟨H,op⟩
  let ch : ChartedSpace (Vec n) H := U.instChartedSpace
  have hsub : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (H : Set S))
  obtain ⟨mi,mul,inv,semi⟩ := restrictFactor H op hmS hiS hss
  let i := (MonoidHom.id (Torus r)).prodMap H.subtype
  let q₀ := q.comp i
  have ci : IsClosedEmbedding i :=
    (IsClosedEmbedding.id (X := Torus r)).prodMap
      (H.isClosed_of_isOpen op).isClosedEmbedding_subtypeVal
  have hp : IsProperMap q₀ := (properQuotient q hq).comp ci.isProperMap
  have sur : Function.Surjective q₀ := by
    obtain ⟨_,_,_,_,_,_,branch⟩ := hq
    obtain ⟨p,hp',-,ds,hr,-⟩ := branch 1
    have ev : ∀ᶠ y in 𝓝 (q 1), (p y).2 ∈ H :=
      ds.continuousAt (op.mem_nhds (by rw [hp'];exact H.one_mem))
    have hn : (q₀.range : Set G) ∈ 𝓝 (q 1) := by
      filter_upwards [ev,hr] with y hy hy'
      exact ⟨((p y).1,⟨(p y).2,hy⟩),hy'⟩
    have ho := q₀.range.isOpen_of_mem_nhds hn
    have hc : IsClopen (q₀.range : Set G) := ⟨q₀.range.isClosed_of_isOpen ho,ho⟩
    have h := hc.eq_univ ⟨1,q₀.range.one_mem⟩
    exact fun y => show y ∈ (q₀.range : Set G) by rw [h];exact Set.mem_univ _
  exact pushExtension (factorExtension n H mul inv semi) q₀ hp sur K hK

end ComplexFiberBundle.Algebra.LieGroups
end
