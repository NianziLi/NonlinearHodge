import NonlinearBKNMorphism.Algebra.LieTheory.CartanSpanningReduction
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.CartanFactors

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

section RestrictQuotient
variable [IsTopologicalGroup G] [ConnectedSpace G]

/-- A quotient presentation restricts to any open subgroup of the second
factor when the target is connected. Its local inverse at one puts an open
neighborhood of one in the image of the restriction. -/
private theorem restrictQuotient (H : Subgroup S) (op : IsOpen (H : Set S))
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) :
    let U : TopologicalSpace.Opens S := ⟨H,op⟩
    letI : ChartedSpace F H := U.instChartedSpace
    FiniteCentralQuotient E F (q.comp ((MonoidHom.id (Torus r)).prodMap H.subtype)) := by
  classical
  let U : TopologicalSpace.Opens S := ⟨H,op⟩
  let _ : ChartedSpace F H := U.instChartedSpace
  let i := (MonoidHom.id (Torus r)).prodMap H.subtype
  let q₀ := q.comp i
  have inj : Function.Injective i := by
    intro x y hy
    exact Prod.ext (congrArg (fun z : Torus r × S => z.1) hy)
      (Subtype.ext (congrArg (fun z : Torus r × S => z.2) hy))
  obtain ⟨-,hfin,hcen,Q,he,dQ,branch⟩ := hq
  have sur : Function.Surjective q₀ := by
    obtain ⟨p,hp,-,ds,hr,-⟩ := branch 1
    have ev : ∀ᶠ y in 𝓝 (q 1), (p y).2 ∈ H :=
      ds.continuousAt (op.mem_nhds (by rw [hp];exact H.one_mem))
    have hn : (q₀.range : Set G) ∈ 𝓝 (q 1) := by
      filter_upwards [ev,hr] with y hy hy'
      exact ⟨((p y).1,⟨(p y).2,hy⟩),hy'⟩
    have ho := q₀.range.isOpen_of_mem_nhds hn
    have hc : IsClopen (q₀.range : Set G) := ⟨q₀.range.isClosed_of_isOpen ho,ho⟩
    have h := hc.eq_univ ⟨1,q₀.range.one_mem⟩
    exact fun y => show y ∈ (q₀.range : Set G) by rw [h];exact Set.mem_univ _
  have hf : Finite q₀.ker := by
    let f : q₀.ker → q.ker := fun a => ⟨i a.val,a.property⟩
    exact Finite.of_injective f (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))
  have hc (k : Torus r × H) (hk : q₀ k = 1) (x : Torus r × H) :
      k * x = x * k := by
    apply inj
    rw [map_mul,map_mul]
    exact hcen _ hk _
  let j : Vec r × H → Vec r × S := fun x => (x.1,x.2.val)
  have dj : MDifferentiable (𝓘(ℂ,Vec r).prod 𝓘(ℂ,F)) (𝓘(ℂ,Vec r).prod 𝓘(ℂ,F)) j := by
    have p1 : MDifferentiable (𝓘(ℂ,Vec r).prod 𝓘(ℂ,F)) 𝓘(ℂ,Vec r)
        (Prod.fst : Vec r × H → Vec r) := mdifferentiable_fst
    have p2 : MDifferentiable (𝓘(ℂ,Vec r).prod 𝓘(ℂ,F)) 𝓘(ℂ,F)
        (Prod.snd : Vec r × H → H) := mdifferentiable_snd
    exact p1.prodMk ((inDiff U).comp p2)
  refine ⟨sur,hf,hc,Q ∘ j,fun a => he (i a),fun a => (dQ (i a)).comp (f := j) (asPoint a) (dj (asPoint a)),?_⟩
  intro a
  obtain ⟨p,hp,dt,ds,hr,hl⟩ := branch (i a)
  let w : G → H := fun y => if h : (p y).2 ∈ H then ⟨(p y).2,h⟩ else a.2
  have ev : ∀ᶠ y in 𝓝 (q (i a)), (p y).2 ∈ H :=
    ds.continuousAt (op.mem_nhds (by rw [hp];exact a.2.property))
  have hw (y : G) (hy : (p y).2 ∈ H) : (w y).val = (p y).2 := by
    simp only [w,dite_eq_left hy]
  let p₀ : G → Torus r × H := fun y => ((p y).1,w y)
  have hpi (y : G) (hy : (p y).2 ∈ H) : i (p₀ y) = p y := Prod.ext rfl (hw y hy)
  refine ⟨p₀,inj ((hpi _ ev.self_of_nhds).trans hp),dt,?_,?_,?_⟩
  · apply (codiff (I := 𝓘(ℂ,E)) U w (q (i a))).mp
    apply ds.congr_of_eventuallyEq
    filter_upwards [ev] with y hy
    exact hw y hy
  · change ∀ᶠ y in 𝓝 (q (i a)), q (i (p₀ y)) = y
    filter_upwards [ev,hr] with y hy heq
    rw [hpi _ hy,heq]
  · have ev' : ∀ᶠ y in 𝓝 (asPoint a), asPoint (p (Q (j y))) = j y :=
      (dj (asPoint a)).continuousAt.eventually hl
    filter_upwards [ev'] with y hy
    have hy' : (p (Q (j y))).2 = y.2.val := congrArg Prod.snd hy
    have hyH : (p (Q (j y))).2 ∈ H := hy'.symm ▸ y.2.property
    exact Prod.ext (congrArg (fun z : Vec r × S => z.1) hy) (Subtype.ext ((hw _ hyH).trans hy'))

end RestrictQuotient

section ConnectedReduction

universe u
variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [SecondCountableTopology G₁] [ConnectedSpace G₁] [ChartedSpace E G₁]
    [IsManifold 𝓘(ℂ,E) ∞ G₁]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

/-- The semisimple factor in the finite central presentation may always
be chosen connected. Restrict the given presentation to the open identity
component, retaining the local inverse germs and the original Lie bracket,
then apply Cartan spanning descent to this restriction. -/
theorem connectedReduction (hG : IsComplexReductive E G₁)
    (L : Subgroup G₁) (hL : IsMaximalCompact L) :
    ∃ (r n : ℕ) (S : Type u) (gs : Group S) (ts : TopologicalSpace S),
      letI : Group S := gs
      letI : TopologicalSpace S := ts
      ∃ cs : ChartedSpace (Vec n) S,
        letI : ChartedSpace (Vec n) S := cs
        T2Space S ∧ SecondCountableTopology S ∧ ConnectedSpace S ∧
        IsManifold 𝓘(ℂ,Vec n) ∞ S ∧ HolMul (Vec n) S ∧
        MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹) ∧
        Semisimple (Vec n) S ∧
        ∃ q : Torus r × S →* G₁, FiniteCentralQuotient E (Vec n) q ∧
          IsProperMap q ∧
          L.comap q = (phases r).prod (factorCompact q L) ∧
          IsMaximalCompact (factorCompact q L) ∧
          (CompactSpans E L ↔ CompactSpans (Vec n) (factorCompact q L)) := by
  obtain ⟨r,n,S,gs,ts,cs,ht,hs,hmfd,hmS,hiS,hss,q,hq⟩ := hG.2.2
  let _ : ContinuousMul G₁ := ⟨hG.1.continuous⟩
  let _ : ContinuousInv G₁ := ⟨hG.2.1.continuous⟩
  let _ : IsTopologicalGroup G₁ := ⟨⟩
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
  let q₀ := q.comp ((MonoidHom.id (Torus r)).prodMap H.subtype)
  have hq₀ : FiniteCentralQuotient E (Vec n) q₀ := restrictQuotient H op q hq
  exact ⟨r,n,H,inferInstance,inferInstance,ch,inferInstance,hsub,conn,mi,mul,inv,
    semi,q₀,hq₀,cartanSpanningForCentralQuotient mul hG q₀ hq₀ L hL⟩

end ConnectedReduction
end ComplexFiberBundle.Algebra.LieGroups.CartanFactors
end
