import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleCompactSpanning
import NonlinearBKNMorphism.Algebra.LieTheory.AnalyticCartanModel
import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleAdjointCovering
import NonlinearBKNMorphism.Algebra.LieTheory.CartanSpanningReduction
import NonlinearBKNMorphism.Geometry.HiggsBundles.AdjointBracketNormalization
import Mathlib.Algebra.Lie.CartanCriterion

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms
open ComplexFiberBundle.Algebra.LieGroups
namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section SmallGroup
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType (adjointAt)
variable (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "VS" => G.model
local notation "GS" => G.carrier
local notation "IC" => 𝓘(ℂ,G.model)

/-- Differentiating the chart of conjugation in its second variable
gives the actual adjoint map, smooth in the first parameter. -/
private theorem adjointModel :
    ContDiffAt ℂ ∞ (fun z => adjointAt (L := VS) ((chartAt VS (1 : GS)).symm z))
      (chartAt VS (1 : GS) 1) := by
  let e := chartAt VS (1 : GS)
  let a := e 1
  let M : VS × VS → VS := fun p => e (e.symm p.1 * e.symm p.2 * (e.symm p.1)⁻¹)
  have ha : (1 : GS) ∈ e.source := mem_chart_source VS _
  have he : e.symm a = 1 := e.left_inv ha
  have h := back_smooth ℂ (p := (1 : GS)) (e.map_source ha)
  have x : ContMDiffAt 𝓘(ℂ,VS × VS) IC ∞ (fun p : VS × VS => p.1) (a,a) :=
    model_smooth contDiff_fst.contDiffAt
  have y : ContMDiffAt 𝓘(ℂ,VS × VS) IC ∞ (fun p : VS × VS => p.2) (a,a) :=
    model_smooth contDiff_snd.contDiffAt
  have hM : ContDiffAt ℂ ∞ M (a,a) := by
    have ht : e.symm a * e.symm a * (e.symm a)⁻¹ ∈ e.source := by
      simpa only [he, one_mul, inv_one] using ha
    have hx := manifold_after x h
    have hy := manifold_after y h
    exact chart_smooth (manifold_after ((hx.mul hy).mul hx.inv)
      (forward_smooth ℂ (E := VS) (p := (1 : GS)) ht))
  have eq : (fun z => fderiv ℂ (fun w => M (z,w)) a) =
      fun z => adjointAt (L := VS) (e.symm z) := by
    funext z
    let g := e.symm z
    have h₁ : ContMDiffAt IC IC ∞ (fun _ : GS => g) 1 := contMDiffAt_const
    have h₂ : ContMDiffAt IC IC ∞ (id : GS → GS) 1 := contMDiffAt_id
    have hh : ContMDiffAt IC IC ∞ (fun t : GS => g * t * g⁻¹) 1 :=
      (h₁.mul h₂).mul h₁.inv
    have hd := chart_derivative hh
    change HasFDerivAt (fun w => chartAt VS (g * 1 * g⁻¹) (g * e.symm w * g⁻¹))
      (adjointAt (L := VS) g) a at hd
    rw [mul_one, mul_inv_cancel] at hd
    exact hd.fderiv
  have hd := smooth_second hM
  rw [eq] at hd
  exact hd

/-- Differentiating a single evaluation of Ad gives the same result as
evaluating the derivative of its endomorphism-valued expression. -/
private theorem evalBracket (u v : VS) :
    groupBracket VS GS u v =
      NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType.groupBracket
        (H := GS) u v := by
  let e := chartAt VS (1 : GS)
  let a := e 1
  let A : VS → VS →L[ℂ] VS := fun z => adjointAt (L := VS) (e.symm z)
  let F : GS → VS := fun g => adjointAt (L := VS) g v
  let ev := ContinuousLinearMap.apply ℂ VS v
  have h : DifferentiableAt ℂ A a := (adjointModel G).differentiableAt (by simp)
  have h1 := ev.hasFDerivAt.comp a h.hasFDerivAt
  have hs : (1 : GS) ∈ e.source := mem_chart_source VS _
  have hc : ContinuousAt F 1 := by
    apply (h1.continuousAt.comp (e.continuousAt hs)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hs] with g hg
    change adjointAt (L := VS) g v = adjointAt (L := VS) (e.symm (e g)) v
    rw [e.left_inv hg]
  have hm : HasMFDerivAt IC IC F 1 (ev.comp (fderiv ℂ A a)) :=
    ⟨hc,h1.hasFDerivWithinAt⟩
  exact congrArg (fun L : VS →L[ℂ] VS => L u) hm.mfderiv

private theorem originField (u : VS) :
    (fun z => leftInvariant (localMul G) z u) =ᶠ[𝓝 (0 : VS)]
      fun z => leftField GS u (z + chartAt VS (1 : GS) 1) := by
  let e := chartAt VS (1 : GS)
  let a := e 1
  have hm : MDifferentiable ((IC).prod IC) IC (fun p : GS × GS => p.1 * p.2) :=
    (contMDiff_mul IC ⊤).mdifferentiable (by simp)
  have hc : ContinuousAt (fun z : VS => (z,(0 : VS))) 0 :=
    continuous_id.continuousAt.prodMk continuousAt_const
  filter_upwards [hc.eventually (localMul_eventually_differentiable G hm)] with z hz
  let M := localMul G
  let T : VS →L[ℂ] (VS × VS) := ContinuousLinearMap.inr ℂ VS VS
  have ht : HasFDerivAt (fun w : VS => (z,w-a)) T a :=
    (hasFDerivAt_const z a).prodMk ((hasFDerivAt_id a).sub_const a)
  have hd : HasFDerivAt M (fderiv ℂ M (z,0)) (z,a-a) := by
    rw [sub_self]; exact hz.hasFDerivAt
  have h := ((hd.comp a ht).add_const a)
  have hh : HasFDerivAt (fun w : VS => e (e.symm (z+a) * e.symm w))
      ((fderiv ℂ M (z,0)).comp T) a := by
    apply h.congr_of_eventuallyEq
    filter_upwards with w
    simp only [Function.comp_apply, M, localMul, decode, encode, e, a, sub_add_cancel]
  change fderiv ℂ M (z,0) (0,u) = fderiv ℂ (fun w : VS => e (e.symm (z+a) * e.symm w)) a u
  rw [hh.fderiv]
  rfl

private theorem originDerivative (u : VS) :
    fderiv ℂ (fun z => leftInvariant (localMul G) z u) 0 =
      fderiv ℂ (leftField GS u) (chartAt VS (1 : GS) 1) := by
  rw [(originField G u).fderiv_eq]
  rw [fderiv_comp_add_right, zero_add]

theorem canonicalBracket (u v : GroupLieAlgebra IC GS) :
    groupBracket VS GS u v = (⁅u,v⁆ : GroupLieAlgebra IC GS) := by
  refine (evalBracket G u v).trans ((bracket_as_left (H := GS) (L := VS) u v).trans ?_)
  refine Eq.trans ?_ (leftBracket_eq_groupLieAlgebra (G := G) u v)
  have eq (w : VS) : leftInvariant (localMul G) 0 w =
      leftField GS w (chartAt VS (1 : GS) 1) := by
    simpa only [zero_add] using (originField G w).self_of_nhds
  unfold leftBracket VectorField.lieBracket
  rw [originDerivative G u,originDerivative G v,← eq u,← eq v]

/-- It suffices to test abelian ideals. Such an ideal has one-step
derived series zero, and Cartan's criterion gives semisimplicity. -/
theorem semisimpleIdentity (h : Semisimple VS GS) : SemisimpleAtIdentity G := by
  let L := GroupLieAlgebra IC GS
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ VS)
  have : LieAlgebra.HasTrivialRadical ℂ L := by
    apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ L).mpr
    intro I hi
    apply LieSubmodule.toSubmodule_injective
    apply h I.toSubmodule
    · intro x y hy
      exact (congrArg (fun z : VS => z ∈ (I.toSubmodule : Submodule ℂ VS))
        (canonicalBracket G x y)).mpr (I.lie_mem (x := x) hy)
    · refine ⟨1, le_bot_iff.mp ?_⟩
      change derivedStep VS GS I.toSubmodule ≤ ⊥
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      change groupBracket VS GS x y = 0
      refine (canonicalBracket G x y).trans ?_
      exact congrArg (fun x : I => (x.val : L)) (trivial_lie_zero I I ⟨x,hx⟩ ⟨y,hy⟩)
  exact LieAlgebra.IsKilling.instSemisimple ℂ L
end SmallGroup

theorem semisimpleSpansSmall (n : ℕ) (S : Type) [Group S] [TopologicalSpace S]
    [ChartedSpace (Vec n) S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ,Vec n) ∞ S] (hm : HolMul (Vec n) S)
    (hi : MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹))
    (hss : Semisimple (Vec n) S) (L : Subgroup S) (hL : IsMaximalCompact L) :
    CompactSpans (Vec n) L := by
  obtain ⟨ha,hg⟩ := analyticModel n S hm hi
  let G : ComplexManifold.{0} := .mk S (Vec n)
  let : Group G.carrier := inferInstanceAs (Group S)
  let : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier := hg
  let : ConnectedSpace G.carrier := inferInstanceAs (ConnectedSpace S)
  exact semisimpleCompactSpans G (semisimpleIdentity G hss) L hL


end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end