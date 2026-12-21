import NonlinearBKNMorphism.Geometry.Mabuchi.SpatialJets
import NonlinearBKNMorphism.Geometry.Mabuchi.AutZeroPreservesKahlerClass
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

noncomputable section

open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
  (Diffeos ChartTest smoothTopology smoothGenerators automorphisms autIdentity autZero)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback (Coord)
open Filter TopologicalSpace
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi

open SpatialJets (chainAt through here nearAgain alongSlice replaceAt compactTestOpen
  iterZeroAt iterSuccAt iterFixedAt)

/- Smooth inversion for the automorphisms occurring in the proof of
Lemma 5.26. All coordinate tests below are the generators used to define
the topology of the real diffeomorphism group in the project. -/

abbrev SmoothAut (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] :=
  ↥(automorphisms (mabuchiManifold n Y))

abbrev AutZeroPoint (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] :=
  ↥(autZero (mabuchiManifold n Y))

namespace AutCharts

theorem realSmooth {n : ℕ} {f : Coord n → Coord n} {z : Coord n}
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp
    (show {w | DifferentiableAt ℂ f w} ∈ 𝓝 z from h)
  have hd : DifferentiableOn ℂ f U := by
    intro w hw
    have hw' : DifferentiableAt ℂ f w := hU hw
    exact hw'.differentiableWithinAt
  have hs := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho hd
  exact (hs.restrict_scalars ℝ).contDiffAt (ho.mem_nhds hz)

private theorem normedSpace_ext {E : Type} [NormedAddCommGroup E]
    (a b : NormedSpace ℝ E)
    (h : @SMul.smul ℝ E a.toModule.toDistribMulAction.toMulAction.toSMul =
      @SMul.smul ℝ E b.toModule.toDistribMulAction.toMulAction.toSMul) : a = b := by
  have e0 {u v : SMul ℝ E} (he : @SMul.smul ℝ E u = @SMul.smul ℝ E v) :
      u = v := by
    cases u
    cases v
    congr 1 <;> exact he
  have e1 {u v : MulAction ℝ E} (he : u.toSMul = v.toSMul) : u = v := by
    rcases u with @⟨s, _⟩
    rcases v with @⟨t, _⟩
    have hst : s = t := by
      first
      | exact he
      | cases s
        cases t
        congr 1 <;> exact he
    cases hst
    rfl
  have e2 {u v : DistribMulAction ℝ E} (he : u.toMulAction = v.toMulAction) :
      u = v := by
    cases u
    cases v
    congr 1 <;> exact he
  have e3 {u v : Module ℝ E} (he : u.toDistribMulAction = v.toDistribMulAction) :
      u = v := by
    cases u
    cases v
    congr 1 <;> exact he
  have hm : a.toModule = b.toModule := e3 (e2 (e1 (e0 h)))
  cases a
  cases b
  congr 1 <;> exact hm

private theorem coord_real (n : ℕ) :
    NormedSpace.restrictScalars ℝ ℂ (Coord n) =
      (inferInstance : NormedSpace ℝ (Coord n)) := by
  apply normedSpace_ext
  funext r v
  change (algebraMap ℝ ℂ r) • v = r • v
  exact IsScalarTower.algebraMap_smul ℂ r v

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ, Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]

def act (a : SmoothAut n Y) (x : Y) : Y := a.val.val x

def invAut (a : SmoothAut n Y) : SmoothAut n Y :=
  ⟨a.val⁻¹,a.property.2,a.property.1⟩

private theorem invAut_twice (a : SmoothAut n Y) : invAut (invAut a) = a := by
  apply Subtype.ext
  exact inv_inv a.val

def chartExpression (p q : Y) (g : Diffeos (mabuchiManifold n Y))
    (z : Coord n) : Coord n :=
  chartAt (Coord n) q (g.val ((chartAt (Coord n) p).symm z))

def coords (p q : Y) (a : SmoothAut n Y) : Coord n → Coord n :=
  chartExpression p q a.val

private abbrev testsWith (R : NormedSpace ℝ (Coord n))
    (W : Set (Diffeos (mabuchiManifold n Y))) : Prop :=
  letI : NormedSpace ℝ (Coord n) := R
  ∃ (p q : Y) (K : Set Y), IsCompact K ∧ K ⊆ (chartAt (Coord n) p).source ∧
    (ChartTest (mabuchiManifold n Y) q K
      (fun g x => fderiv ℝ (chartExpression p q g) (chartAt (Coord n) p x)) W ∨
     ChartTest (mabuchiManifold n Y) q K
      (fun g x => chartAt (Coord n) q (g.val x)) W ∨
     ∃ j : ℕ, ChartTest (mabuchiManifold n Y) q K
      (fun g x => iteratedFDeriv ℝ (j+2) (chartExpression p q g)
        (chartAt (Coord n) p x)) W)

private theorem tests_iff (W : Set (Diffeos (mabuchiManifold n Y))) :
    W ∈ smoothGenerators (mabuchiManifold n Y) ↔
      testsWith (inferInstance : NormedSpace ℝ (Coord n)) W := by
  have h : W ∈ smoothGenerators (mabuchiManifold n Y) ↔
      testsWith (NormedSpace.restrictScalars ℝ ℂ (Coord n)) W := by rfl
  rw [coord_real n] at h
  exact h

private def Admissible {F : Type} [TopologicalSpace F] (p q : Y)
    (d : Diffeos (mabuchiManifold n Y) → Y → F) : Prop :=
  ∀ (K : Set Y) (W : Set (Diffeos (mabuchiManifold n Y))),
    IsCompact K → K ⊆ (chartAt (Coord n) p).source →
    ChartTest (mabuchiManifold n Y) q K d W →
    W ∈ smoothGenerators (mabuchiManifold n Y)

variable [CompactSpace Y]

private theorem jointTest {F : Type} [TopologicalSpace F]
    (p q : Y) (a : SmoothAut n Y) (x : Y)
    (hp : x ∈ (chartAt (Coord n) p).source)
    (hq : act a x ∈ (chartAt (Coord n) q).source)
    (d : Diffeos (mabuchiManifold n Y) → Y → F)
    (ha : Admissible p q d) (hd : ContinuousAt (d a.val) x) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    (∀ᶠ t in 𝓝 (a,x), act t.1 t.2 ∈ (chartAt (Coord n) q).source) ∧
    ContinuousAt (fun t : SmoothAut n Y × Y => d t.1.val t.2) (a,x) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  have aux (U : Set F) (hU : U ∈ 𝓝 (d a.val x)) :
      ∀ᶠ t in 𝓝 (a,x), act t.1 t.2 ∈ (chartAt (Coord n) q).source ∧
        d t.1.val t.2 ∈ U := by
    obtain ⟨V,hVU,ho,hv⟩ := mem_nhds_iff.mp hU
    let B := {y : Y | y ∈ (chartAt (Coord n) p).source ∧
      act a y ∈ (chartAt (Coord n) q).source ∧ d a.val y ∈ V}
    have hac : ContinuousAt (act a) x := (a.property.1 x).continuousAt
    have hs : ∀ᶠ y in 𝓝 x, act a y ∈ (chartAt (Coord n) q).source :=
      hac ((chartAt (Coord n) q).open_source.mem_nhds hq)
    have ht : ∀ᶠ y in 𝓝 x, d a.val y ∈ V := hd (ho.mem_nhds hv)
    have hB : B ∈ 𝓝 x := by
      filter_upwards [(chartAt (Coord n) p).open_source.mem_nhds hp,hs,ht]
        with y hy hy' hy''
      exact ⟨hy,hy',hy''⟩
    obtain ⟨K,h₁,h₂,h₃⟩ := exists_mem_nhds_isClosed_subset hB
    have hK : K ∈ 𝓝 x := by assumption
    have hc : IsClosed K := by assumption
    have hsub : K ⊆ B := by assumption
    let W := {g : Diffeos (mabuchiManifold n Y) | ∀ y ∈ K,
      g.val y ∈ (chartAt (Coord n) q).source ∧ d g y ∈ V}
    have hw : W ∈ smoothGenerators (mabuchiManifold n Y) :=
      ha K W hc.isCompact (fun _ hy => (hsub hy).1) ⟨V,ho,rfl⟩
    have how : IsOpen W := isOpen_generateFrom_of_mem hw
    have haw : a.val ∈ W := fun _ hy => (hsub hy).2
    have hfst : ContinuousAt (fun t : SmoothAut n Y × Y => t.1.val) (a,x) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have hsnd : ContinuousAt (fun t : SmoothAut n Y × Y => t.2) (a,x) :=
      continuous_snd.continuousAt
    have hw' : ∀ᶠ t in 𝓝 (a,x), t.1.val ∈ W := hfst (how.mem_nhds haw)
    have hk' : ∀ᶠ t in 𝓝 (a,x), t.2 ∈ K := hsnd hK
    filter_upwards [hw',hk'] with t htw htk
    exact ⟨(htw t.2 htk).1,hVU (htw t.2 htk).2⟩
  refine ⟨(aux Set.univ univ_mem).mono fun _ h => h.1,?_⟩
  intro U hU
  exact (aux U hU).mono fun _ h => h.2

theorem continuous_act :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous (fun t : SmoothAut n Y × Y => act t.1 t.2) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a,x⟩
  let y := act a x
  let c := chartAt (Coord n) y
  have hy : y ∈ c.source := mem_chart_source (Coord n) y
  have hd : ContinuousAt (fun w => c (act a w)) x :=
    chainAt x (act a) c (a.property.1 x).continuousAt (c.continuousAt hy)
  have ht := jointTest x y a x (mem_chart_source (Coord n) x) hy
    (fun g w => c (g.val w))
    (fun K W hk hs hw => (tests_iff W).mpr
      ⟨x,y,K,hk,hs,Or.inr (Or.inl hw)⟩) hd
  have hi := chainAt (a,x) (fun t : SmoothAut n Y × Y => c (act t.1 t.2))
    c.symm ht.2 (c.symm.continuousAt (c.map_source hy))
  exact replaceAt (v := fun t : SmoothAut n Y × Y => act t.1 t.2) hi
    (ht.1.mono fun _ h => c.left_inv h)

/-- Compactness makes the projection of the closed inverse graph closed.
This gives joint continuity of inverse evaluation, including a moving
point of the compact manifold. -/
private theorem continuous_inverse_eval :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous (fun t : SmoothAut n Y × Y => act (invAut t.1) t.2) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  refine continuous_iff_isClosed.mpr ?_
  intro C hC
  let S : Set ((SmoothAut n Y × Y) × Y) :=
    {t | t.2 ∈ C ∧ act t.1.1 t.2 = t.1.2}
  have ha : Continuous (fun t : (SmoothAut n Y × Y) × Y => act t.1.1 t.2) :=
    (continuous_act (n := n) (Y := Y)).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hs : IsClosed S := (hC.preimage continuous_snd).inter
    (isClosed_eq ha (continuous_snd.comp continuous_fst))
  have he : (fun t : SmoothAut n Y × Y => act (invAut t.1) t.2) ⁻¹' C =
      Prod.fst '' S := by
    apply Set.ext
    intro t
    constructor
    · intro h
      refine ⟨(t,act (invAut t.1) t.2),⟨h,?_⟩,rfl⟩
      exact t.1.val.val.apply_symm_apply t.2
    · rintro ⟨⟨u,y⟩,⟨hy,hey⟩,hu⟩
      change u = t at hu
      subst u
      change t.1.val.val y = t.2 at hey
      change t.1.val.val.symm t.2 ∈ C
      rw [← hey, Equiv.symm_apply_apply]
      exact hy
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

private theorem region (u : SmoothAut n Y → SmoothAut n Y)
    (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act (u a) ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous (fun t : SmoothAut n Y × Y => act (u t.1) t.2) →
    (∀ᶠ t in 𝓝 (a,z), t.2 ∈ (chartAt (Coord n) p).target ∧
      act (u t.1) ((chartAt (Coord n) p).symm t.2) ∈ (chartAt (Coord n) q).source) ∧
    ContinuousAt (fun t : SmoothAut n Y × Coord n => coords p q (u t.1) t.2) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  intro hu
  let c := chartAt (Coord n) p
  let d := chartAt (Coord n) q
  let v : SmoothAut n Y × Coord n → Y := fun t => act (u t.1) (c.symm t.2)
  have hv : ContinuousAt v (a,z) :=
    chainAt (a,z) (fun t : SmoothAut n Y × Coord n => (t.1,c.symm t.2))
      (fun t : SmoothAut n Y × Y => act (u t.1) t.2)
      (continuous_fst.continuousAt.prodMk
        (chainAt (a,z) Prod.snd c.symm continuous_snd.continuousAt
          (c.symm.continuousAt hz))) hu.continuousAt
  have h1 : ∀ᶠ t in 𝓝 (a,z), t.2 ∈ c.target :=
    (show ContinuousAt (@Prod.snd (SmoothAut n Y) (Coord n)) (a,z) from
      continuous_snd.continuousAt) (c.open_target.mem_nhds hz)
  have h2 : ∀ᶠ t in 𝓝 (a,z), v t ∈ d.source := hv (d.open_source.mem_nhds hq)
  exact ⟨h1.and h2,chainAt (a,z) v d hv (d.continuousAt hq)⟩

private theorem coord_hol (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source) :
    DifferentiableAt ℂ (coords p q a) z := by
  let c := chartAt (Coord n) p
  have hi := (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) p).symm.mdifferentiableAt hz
  have ho := (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) q).mdifferentiableAt hq
  have hm : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (act a ∘ fun w => c.symm w) z :=
    (a.property.1 (c.symm z)).comp z hi
  have hcomp : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      ((fun y : Y => chartAt (Coord n) q y) ∘ (act a ∘ fun w => c.symm w)) z :=
    ho.comp z hm
  exact mdifferentiableAt_iff_differentiableAt.mp hcomp

private theorem coord_smooth (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source) :
    ContDiffAt ℝ ∞ (coords p q a) z := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  have hs := (region id p q a z hz hq (continuous_act (n := n) (Y := Y))).1
  apply realSmooth
  filter_upwards [alongSlice hs] with w hw
  exact coord_hol p q a w hw.1 hw.2

private theorem jointCoordinateTest {F : Type} [TopologicalSpace F]
    (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source)
    (d : Diffeos (mabuchiManifold n Y) → Coord n → F)
    (ha : Admissible p q (fun g x => d g (chartAt (Coord n) p x)))
    (hd : ContinuousAt (d a.val) z) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    ContinuousAt (fun t : SmoothAut n Y × Coord n => d t.1.val t.2) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  let c := chartAt (Coord n) p
  have hd' : ContinuousAt (d a.val) (c (c.symm z)) := by
    rw [c.right_inv hz]
    exact hd
  have ht := (jointTest p q a (c.symm z) (c.map_target hz) hq
    (fun g x => d g (c x)) ha
    (chainAt (c.symm z) c (d a.val) (c.continuousAt (c.map_target hz)) hd')).2
  let v : SmoothAut n Y × Coord n → SmoothAut n Y × Y := fun t => (t.1,c.symm t.2)
  have hv : ContinuousAt v (a,z) := continuous_fst.continuousAt.prodMk
    (chainAt (a,z) Prod.snd c.symm continuous_snd.continuousAt
      (c.symm.continuousAt hz))
  have hc := chainAt (a,z) v (fun t : SmoothAut n Y × Y => d t.1.val (c t.2)) hv ht
  refine replaceAt (v := fun t : SmoothAut n Y × Coord n => d t.1.val t.2) hc ?_
  have hn : ∀ᶠ t in 𝓝 (a,z), t.2 ∈ c.target :=
    (show ContinuousAt (@Prod.snd (SmoothAut n Y) (Coord n)) (a,z) from
      continuous_snd.continuousAt) (c.open_target.mem_nhds hz)
  filter_upwards [hn] with t ht'
  exact congrArg (d t.1.val) (c.right_inv ht')

/-- The three kinds of smooth generators supply the jointly continuous
coordinate jets of every finite order. -/
theorem forwardCoordinates (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source)
    (k : ℕ) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    SpatialJets k (coords (n := n) p q) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  obtain ⟨hreg,hv⟩ := region id p q a z hz hq (continuous_act (n := n) (Y := Y))
  have hs := coord_smooth p q a z hz hq
  let Φ := fun t : SmoothAut n Y × Coord n => coords p q t.1
  refine SpatialJets.ofIter k ?_ ?_
  · filter_upwards [hreg] with t ht
    exact coord_smooth p q t.1 t.2 ht.1 ht.2
  · intro j
    cases j with
    | zero => exact (iterZeroAt Φ Prod.snd (a,z)).mpr hv
    | succ j =>
      cases j with
      | zero =>
        refine (iterSuccAt Φ Prod.snd (a,z) 0).mpr ?_
        refine (iterZeroAt (fun t => fderiv ℝ (Φ t)) Prod.snd (a,z)).mpr ?_
        have hD : ContDiffAt ℝ ∞ (fderiv ℝ (coords p q a)) z :=
          hs.fderiv_right (by simp)
        refine jointCoordinateTest p q a z hz hq
          (fun g => fderiv ℝ (chartExpression p q g)) ?_ hD.continuousAt
        intro K W hk hsub hw
        exact (tests_iff W).mpr ⟨p,q,K,hk,hsub,Or.inl hw⟩
      | succ j =>
        refine jointCoordinateTest p q a z hz hq
          (fun g => iteratedFDeriv ℝ (j+2) (chartExpression p q g)) ?_
          (iterFixedAt (j+2) hs)
        intro K W hk hsub hw
        exact (tests_iff W).mpr ⟨p,q,K,hk,hsub,Or.inr (Or.inr ⟨j,hw⟩)⟩

private theorem swapped (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source) :
    coords p q a z ∈ (chartAt (Coord n) q).target ∧
    act (invAut a) ((chartAt (Coord n) q).symm (coords p q a z)) ∈
      (chartAt (Coord n) p).source := by
  let c := chartAt (Coord n) p
  let d := chartAt (Coord n) q
  refine ⟨d.map_source hq,?_⟩
  change a.val.val.symm (d.symm (d (act a (c.symm z)))) ∈ c.source
  rw [d.left_inv hq]
  change a.val.val.symm (a.val.val (c.symm z)) ∈ c.source
  rw [Equiv.symm_apply_apply]
  exact c.map_target hz

private theorem cancel (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act a ((chartAt (Coord n) p).symm z) ∈ (chartAt (Coord n) q).source) :
    coords q p (invAut a) ∘ coords p q a =ᶠ[𝓝 z] id := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  let c := chartAt (Coord n) p
  let d := chartAt (Coord n) q
  have hs := (region id p q a z hz hq (continuous_act (n := n) (Y := Y))).1
  filter_upwards [alongSlice hs] with w hw
  have hw' : act a (c.symm w) ∈ d.source := hw.2
  change c (a.val.val.symm (d.symm (d (act a (c.symm w))))) = w
  rw [d.left_inv hw']
  change c (a.val.val.symm (a.val.val (c.symm w))) = w
  rw [Equiv.symm_apply_apply,c.right_inv hw.1]

private theorem inverseCoordinates (p q : Y) (a : SmoothAut n Y) (z : Coord n)
    (hz : z ∈ (chartAt (Coord n) p).target)
    (hq : act (invAut a) ((chartAt (Coord n) p).symm z) ∈
      (chartAt (Coord n) q).source) (k : ℕ) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    SpatialJets k (fun b : SmoothAut n Y => coords p q (invAut b)) (a,z) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  obtain ⟨hreg,hv⟩ := region invAut p q a z hz hq
    (continuous_inverse_eval (n := n) (Y := Y))
  refine SpatialJets.ofInverse (f := coords (n := n) q p)
    (g := fun b : SmoothAut n Y => coords p q (invAut b)) k hv ?_ ?_
  · have hs := swapped p q (invAut a) z hz hq
    rw [invAut_twice] at hs
    exact fun j => forwardCoordinates q p a (coords p q (invAut a) z) hs.1 hs.2 j
  · filter_upwards [hreg] with t ht
    have hs := swapped p q (invAut t.1) t.2 ht.1 ht.2
    rw [invAut_twice] at hs
    have hc := cancel p q (invAut t.1) t.2 ht.1 ht.2
    rw [invAut_twice] at hc
    exact ⟨(coord_smooth p q (invAut t.1) t.2 ht.1 ht.2).differentiableAt (by simp),
      (coord_smooth q p t.1 (coords p q (invAut t.1) t.2) hs.1 hs.2).differentiableAt
        (by simp),hc,cancel q p t.1 (coords p q (invAut t.1) t.2) hs.1 hs.2⟩

private theorem openInverseTest {F : Type} [TopologicalSpace F] (q : Y)
    (K : Set Y) (hK : IsCompact K)
    {d : Diffeos (mabuchiManifold n Y) → Y → F}
    {W : Set (Diffeos (mabuchiManifold n Y))}
    (hw : ChartTest (mabuchiManifold n Y) q K d W) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    (∀ (a : SmoothAut n Y) (x : Y), x ∈ K →
      act (invAut a) x ∈ (chartAt (Coord n) q).source →
      ContinuousAt (fun t : SmoothAut n Y × Y => d (invAut t.1).val t.2) (a,x)) →
    IsOpen ((fun a : SmoothAut n Y => (invAut a).val) ⁻¹' W) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  intro hd
  obtain ⟨V,hV,rfl⟩ := hw
  refine compactTestOpen K hK (fun a : SmoothAut n Y => fun x =>
    act (invAut a) x ∈ (chartAt (Coord n) q).source ∧ d (invAut a).val x ∈ V) ?_
  intro a ha x hx
  have hax := ha x hx
  have hc : ContinuousAt (fun t : SmoothAut n Y × Y => act (invAut t.1) t.2) (a,x) :=
    (continuous_inverse_eval (n := n) (Y := Y)).continuousAt
  have hs : ∀ᶠ t in 𝓝 (a,x), act (invAut t.1) t.2 ∈ (chartAt (Coord n) q).source :=
    hc ((chartAt (Coord n) q).open_source.mem_nhds hax.1)
  have ht : ∀ᶠ t in 𝓝 (a,x), d (invAut t.1).val t.2 ∈ V :=
    hd a x hx hax.1 (hV.mem_nhds hax.2)
  exact hs.and ht

private theorem sourceCompose {F : Type} [TopologicalSpace F]
    (p : Y) (a : SmoothAut n Y) (x : Y) (hx : x ∈ (chartAt (Coord n) p).source)
    (d : SmoothAut n Y → Coord n → F) :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    ContinuousAt (fun t : SmoothAut n Y × Coord n => d t.1 t.2)
      (a,chartAt (Coord n) p x) →
    ContinuousAt (fun t : SmoothAut n Y × Y => d t.1 (chartAt (Coord n) p t.2)) (a,x) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  intro hd
  let c := chartAt (Coord n) p
  exact chainAt (a,x) (fun t : SmoothAut n Y × Y => (t.1,c t.2))
    (fun t : SmoothAut n Y × Coord n => d t.1 t.2)
    (continuous_fst.continuousAt.prodMk
      (chainAt (a,x) Prod.snd c continuous_snd.continuousAt (c.continuousAt hx))) hd

/-- Inversion on the biholomorphic locus with its induced smooth topology. -/
theorem continuous_invAut :
    letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
      smoothTopology (mabuchiManifold n Y)
    Continuous (invAut : SmoothAut n Y → SmoothAut n Y) := by
  letI : TopologicalSpace (Diffeos (mabuchiManifold n Y)) :=
    smoothTopology (mabuchiManifold n Y)
  suffices h : Continuous (fun a : SmoothAut n Y => (invAut a).val) from
    h.subtype_mk (fun a => (invAut a).property)
  refine continuous_generateFrom_iff.mpr ?_
  intro W hw
  obtain ⟨p,q,K,hK,hp,ht⟩ := (tests_iff W).mp hw
  rcases ht with hd | hv | ⟨j,hj⟩
  · apply openInverseTest q K hK hd
    intro a x hx hq
    let c := chartAt (Coord n) p
    have hs : x ∈ c.source := hp hx
    have ho : act (invAut a) (c.symm (c x)) ∈ (chartAt (Coord n) q).source := by
      rw [c.left_inv hs]
      exact hq
    have h := inverseCoordinates p q a (c x) (c.map_source hs) ho 1
    exact sourceCompose p a x hs (fun b => fderiv ℝ (coords p q (invAut b))) h.diff.value
  · apply openInverseTest q K hK hv
    intro a x hx hq
    exact chainAt (a,x) (fun t : SmoothAut n Y × Y => act (invAut t.1) t.2)
      (chartAt (Coord n) q) (continuous_inverse_eval (n := n) (Y := Y)).continuousAt
      ((chartAt (Coord n) q).continuousAt hq)
  · apply openInverseTest q K hK hj
    intro a x hx hq
    let c := chartAt (Coord n) p
    have hs : x ∈ c.source := hp hx
    have ho : act (invAut a) (c.symm (c x)) ∈ (chartAt (Coord n) q).source := by
      rw [c.left_inv hs]
      exact hq
    have h := inverseCoordinates p q a (c x) (c.map_source hs) ho (j+2)
    exact sourceCompose p a x hs
      (fun b => iteratedFDeriv ℝ (j+2) (coords p q (invAut b))) h.iterate

/-- The image of the identity component under inversion is preconnected
and contains the identity. -/
theorem inv_mem_autZero (f : Diffeos (mabuchiManifold n Y))
    (hf : f ∈ autZero (mabuchiManifold n Y)) :
    f⁻¹ ∈ autZero (mabuchiManifold n Y) := by
  let M := mabuchiManifold n Y
  letI : TopologicalSpace (Diffeos M) := smoothTopology M
  obtain ⟨a,ha,he⟩ := hf
  have hc : IsPreconnected (connectedComponent (autIdentity M)) := by
    apply isPreconnected_connectedComponent
  have him := hc.image (invAut : SmoothAut n Y → SmoothAut n Y)
    (continuous_invAut (n := n) (Y := Y)).continuousOn
  have hi : autIdentity M ∈ (invAut : SmoothAut n Y → SmoothAut n Y) ''
      connectedComponent (autIdentity M) := by
    refine ⟨autIdentity M,?_,?_⟩
    · apply mem_connectedComponent
    · apply Subtype.ext
      change (1 : Diffeos M)⁻¹ = 1
      exact inv_one
  refine ⟨invAut a,him.subset_connectedComponent hi ⟨a,ha,rfl⟩,?_⟩
  exact congrArg (fun g : Diffeos M => g⁻¹) he

end AutCharts
end ComplexFiberBundle.Geometry.Mabuchi
end
