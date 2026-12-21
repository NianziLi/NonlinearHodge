import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34.
Coordinate calculus for the integration of a real Lie algebra map.
The differential and the derivative of the adjoint action use the
identity charts of RealFormDifferentialExtension. LeftDeriv expresses
the differential after translating the value back to the identity.
-/

open Filter Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Algebra.LieGroups.RealIntegration

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

theorem atLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {y : Y} (h : ContinuousAt f x) (e : f x = y) :
    Tendsto f (𝓝 x) (𝓝 y) := by
  rw [← e]
  exact h

theorem nearNear {X : Type*} [TopologicalSpace X] {x : X} {P : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds hx] with y hy
  exact Filter.mem_of_superset (ho.mem_nhds hy) hs

theorem topologicalLie (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] : IsTopologicalGroup G := by
  have hm : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => p.1 * p.2) := by apply contMDiff_mul
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun g : G => g⁻¹) := by
    apply contMDiff_inv
  letI : ContinuousMul G := ⟨hm.continuous⟩
  letI : ContinuousInv G := ⟨hi.continuous⟩
  exact ⟨⟩

abbrev unitChart (E G : Type*) [TopologicalSpace E] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] := chartAt E (1 : G)

section Chart

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

theorem unitMem : unitCoord E G ∈ (unitChart E G).target :=
  (unitChart E G).map_source (mem_chart_source E (1 : G))

theorem decodeOne : (unitChart E G).symm (unitCoord E G) = 1 :=
  (unitChart E G).left_inv (mem_chart_source E (1 : G))

theorem encodeLimit : Tendsto (unitChart E G) (𝓝 (1 : G)) (𝓝 (unitCoord E G)) :=
  (unitChart E G).continuousAt (mem_chart_source E (1 : G))

theorem decodeLimit : Tendsto (unitChart E G).symm (𝓝 (unitCoord E G)) (𝓝 (1 : G)) :=
  atLimit ((unitChart E G).symm.continuousAt (unitMem E G)) (decodeOne E G)

def productCoord (z : E × E) : E :=
  unitChart E G ((unitChart E G).symm z.1 * (unitChart E G).symm z.2)

end Chart

section Definitions

variable {X E G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

structure BasedDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (f : X → G) (D : X →L[ℝ] E) (x : X) : Prop where
  cont : ContinuousAt f x
  val : f x = 1
  diff : HasFDerivAt (fun y => unitChart E G (f y)) D x

def LeftDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (f : X → G) (D : X →L[ℝ] E) (x : X) : Prop :=
  BasedDeriv E (fun y => (f x)⁻¹ * f y) D x

def adj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (g : G) : E →L[ℝ] E :=
  fderiv ℝ (coordMap E E (conjugateBy g)) (unitCoord E G)

def move (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (g : G) (z : E) : E :=
  unitChart E G (g * (unitChart E G).symm z)

def frame (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (z : E) : E →L[ℝ] E :=
  fderiv ℝ (move E ((unitChart E G).symm z)) (unitCoord E G)

variable {f g : X → G} {D B : X →L[ℝ] E} {x : X}

theorem LeftDeriv.based (h : LeftDeriv E f D x) :
    BasedDeriv E (fun y => (f x)⁻¹ * f y) D x := h

theorem BasedDeriv.left (h : BasedDeriv E f D x) : LeftDeriv E f D x := by
  simpa only [LeftDeriv,h.val,inv_one,one_mul] using h

theorem LeftDeriv.at_one (h : LeftDeriv E f D x) (e : f x = 1) :
    BasedDeriv E f D x := by
  simpa only [LeftDeriv,e,inv_one,one_mul] using h

theorem LeftDeriv.unique (h : LeftDeriv E f D x) (k : LeftDeriv E f B x) : D = B :=
  h.based.diff.unique k.based.diff

theorem BasedDeriv.cancel (h : BasedDeriv E f D x) :
    ∀ᶠ y in 𝓝 x, (unitChart E G).symm (unitChart E G (f y)) = f y := by
  have t := atLimit h.cont h.val
  filter_upwards [t ((unitChart E G).open_source.mem_nhds
    (mem_chart_source E (1 : G)))] with y hy
  exact (unitChart E G).left_inv hy

theorem LeftDeriv.congr (h : LeftDeriv E f D x) (he : g =ᶠ[𝓝 x] f) :
    LeftDeriv E g D x := by
  have eq : (fun y => (g x)⁻¹ * g y) =ᶠ[𝓝 x] (fun y => (f x)⁻¹ * f y) := by
    filter_upwards [he] with y hy
    rw [he.eq_of_nhds,hy]
  refine ⟨?_,inv_mul_cancel _,?_⟩
  · exact (atLimit h.based.cont eq.eq_of_nhds.symm).congr' eq.symm
  · refine h.based.diff.congr_of_eventuallyEq ?_
    filter_upwards [eq] with y hy
    exact congrArg (unitChart E G) hy

theorem LeftDeriv.comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : Y → X} {y : Y} {A : Y →L[ℝ] X}
    (h : LeftDeriv E f D (k y)) (dk : HasFDerivAt k A y) :
    LeftDeriv E (fun t => f (k t)) (D.comp A) y :=
  ⟨h.based.cont.comp dk.continuousAt,inv_mul_cancel _,h.based.diff.comp y dk⟩

theorem LeftDeriv.lmul (h : LeftDeriv E f D x) (a : G) :
    LeftDeriv E (fun y => a * f y) D x := by
  simpa only [LeftDeriv,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h

theorem LeftDeriv.continuousAt [IsTopologicalGroup G] (h : LeftDeriv E f D x) :
    ContinuousAt f x := by
  have hc : ContinuousAt (fun _ : X => f x) x := continuousAt_const
  have hm : ContinuousAt (fun y => f x * ((f x)⁻¹ * f y)) x :=
    hc.mul h.based.cont
  simpa only [mul_inv_cancel_left] using hm

end Definitions

theorem basedDecode (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    BasedDeriv E (unitChart E G).symm (ContinuousLinearMap.id ℝ E) (unitCoord E G) := by
  refine ⟨(unitChart E G).symm.continuousAt (unitMem E G),decodeOne E G,?_⟩
  refine (hasFDerivAt_id (𝕜 := ℝ) (unitCoord E G)).congr_of_eventuallyEq ?_
  filter_upwards [(unitChart E G).open_target.mem_nhds (unitMem E G)] with z hz
  exact (unitChart E G).right_inv hz

section Product

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ,E) ∞ G]

private theorem productRegular : ContDiffAt ℝ ∞ (productCoord E G)
    (unitCoord E G,unitCoord E G) := by
  have hm : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => p.1 * p.2) := by apply contMDiff_mul
  have d := (contMDiffAt_iff.mp (hm (1,1))).2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : E × E => chartAt E ((1 : G) * 1)
    ((chartAt E (1 : G)).symm z.1 * (chartAt E (1 : G)).symm z.2))
      (unitCoord E G,unitCoord E G) at d
  rw [one_mul] at d
  exact d

theorem frameRegular : ContDiffAt ℝ ∞ (frame E G) (unitCoord E G) := by
  unfold frame
  refine ContDiffAt.fderiv (f := fun z : E => move E ((unitChart E G).symm z))
    (g := fun _ : E => unitCoord E G) (productRegular E G) ?_ ?_
  · exact contDiffAt_const
  · decide

private theorem productDerivative :
    HasFDerivAt (productCoord E G)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
      (unitCoord E G,unitCoord E G) := by
  let p := unitCoord E G
  let I := ContinuousLinearMap.id ℝ E
  let D := fderiv ℝ (productCoord E G) (p,p)
  have hd : HasFDerivAt (productCoord E G) D (p,p) :=
    ((productRegular E G).differentiableAt (by decide)).hasFDerivAt
  have di : HasFDerivAt (id : E → E) I p := hasFDerivAt_id (𝕜 := ℝ) p
  have a : D.comp (I.prod (0 : E →L[ℝ] E)) = I := by
    let j (z : E) := (z,p)
    have du : HasFDerivAt j (I.prod (0 : E →L[ℝ] E)) p :=
      di.prodMk (hasFDerivAt_const p p)
    have hj : HasFDerivAt (productCoord E G) D (j p) := hd
    refine (hj.comp p du).unique (di.congr_of_eventuallyEq ?_)
    filter_upwards [(unitChart E G).open_target.mem_nhds (unitMem E G)] with z hz
    change unitChart E G ((unitChart E G).symm z *
      (unitChart E G).symm (unitCoord E G)) = z
    rw [decodeOne,mul_one,(unitChart E G).right_inv hz]
  have b : D.comp ((0 : E →L[ℝ] E).prod I) = I := by
    have du : HasFDerivAt (fun z => (p,z)) ((0 : E →L[ℝ] E).prod I) p :=
      (hasFDerivAt_const p p).prodMk di
    refine (hd.comp p du).unique (di.congr_of_eventuallyEq ?_)
    filter_upwards [(unitChart E G).open_target.mem_nhds (unitMem E G)] with z hz
    change unitChart E G ((unitChart E G).symm (unitCoord E G) *
      (unitChart E G).symm z) = z
    rw [decodeOne,one_mul,(unitChart E G).right_inv hz]
  have eq : D = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    intro z
    have ha : D (z.1,0) = z.1 := DFunLike.congr_fun a z.1
    have hb : D (0,z.2) = z.2 := DFunLike.congr_fun b z.2
    change D z = z.1 + z.2
    calc
      D z = D ((z.1,0) + (0,z.2)) := by simp
      _ = z.1 + z.2 := by rw [map_add,ha,hb]
  rw [← eq]
  exact hd

private theorem jointConjugation :
    ContDiffAt ℝ ∞ (Function.uncurry (conjugationCoord E G))
      (unitCoord E G,unitCoord E G) := by
  have a : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => conjugateBy p.1 p.2) := (a.mul b).mul a.inv
  have d := (contMDiffAt_iff.mp (h (1,1))).2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : E × E => chartAt E (conjugateBy (1 : G) 1)
    (conjugateBy ((chartAt E (1 : G)).symm z.1)
      ((chartAt E (1 : G)).symm z.2))) (unitCoord E G,unitCoord E G) at d
  rw [show conjugateBy (1 : G) 1 = 1 by simp [conjugateBy]] at d
  exact d

private theorem adjointDerivative :
    HasFDerivAt (adjointCoord ℝ E G) (tangentBracket ℝ E G) (unitCoord E G) := by
  have hd : ContDiffAt ℝ 1 (adjointCoord ℝ E G) (unitCoord E G) := by
    unfold adjointCoord
    refine ContDiffAt.fderiv (f := conjugationCoord E G)
      (g := fun _ : E => unitCoord E G) (jointConjugation E G) ?_ ?_
    · exact contDiffAt_const
    · decide
  exact (hd.differentiableAt (by decide)).hasFDerivAt

end Product

section Operations

variable {X E G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
  {f g : X → G} {D B : X →L[ℝ] E} {x : X}

theorem BasedDeriv.mul (h : BasedDeriv E f D x) (k : BasedDeriv E g B x) :
    BasedDeriv E (fun y => f y * g y) (D + B) x := by
  have hm : HasFDerivAt (productCoord E G)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
      (unitChart E G (f x),unitChart E G (g x)) := by
    rw [h.val,k.val]
    exact productDerivative E G
  have hd := hm.comp x (h.diff.prodMk k.diff)
  have eq : (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E).comp
      (D.prod B) = D + B := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [eq] at hd
  refine ⟨h.cont.mul k.cont,by rw [h.val,k.val,one_mul],?_⟩
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.cancel,k.cancel] with y hy hz
  change unitChart E G (f y * g y) = unitChart E G
    ((unitChart E G).symm (unitChart E G (f y)) *
      (unitChart E G).symm (unitChart E G (g y)))
  rw [hy,hz]

theorem BasedDeriv.smoothMul (h : BasedDeriv E f D x) (k : BasedDeriv E g B x)
    (hf : ContDiffAt ℝ ∞ (fun y => unitChart E G (f y)) x)
    (hg : ContDiffAt ℝ ∞ (fun y => unitChart E G (g y)) x) :
    ContDiffAt ℝ ∞ (fun y => unitChart E G (f y * g y)) x := by
  have hm : ContDiffAt ℝ ∞ (productCoord E G)
      (unitChart E G (f x),unitChart E G (g x)) := by
    rw [h.val,k.val]
    exact productRegular E G
  refine (hm.comp x (hf.prodMk hg)).congr_of_eventuallyEq ?_
  filter_upwards [h.cancel,k.cancel] with y hy hz
  change unitChart E G (f y * g y) = unitChart E G
    ((unitChart E G).symm (unitChart E G (f y)) *
      (unitChart E G).symm (unitChart E G (g y)))
  rw [hy,hz]

private theorem BasedDeriv.post (h : BasedDeriv E f D x) (u : G → G)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u) (hu1 : u 1 = 1) :
    BasedDeriv E (fun y => u (f y))
      ((fderiv ℝ (coordMap E E u) (unitCoord E G)).comp D) x := by
  have d := (contMDiffAt_iff.mp (hu 1)).2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : E => chartAt E (u 1)
    (u ((unitChart E G).symm z))) (unitCoord E G) at d
  rw [hu1] at d
  have du : HasFDerivAt (coordMap E E u) (fderiv ℝ (coordMap E E u)
      (unitCoord E G)) (unitChart E G (f x)) := by
    rw [h.val]
    exact (d.differentiableAt (by decide)).hasFDerivAt
  refine ⟨hu.continuous.continuousAt.comp h.cont,by rw [h.val,hu1],?_⟩
  refine (du.comp x h.diff).congr_of_eventuallyEq ?_
  filter_upwards [h.cancel] with y hy
  change unitChart E G (u (f y)) = unitChart E G
    (u ((unitChart E G).symm (unitChart E G (f y))))
  rw [hy]

theorem BasedDeriv.inv (h : BasedDeriv E f D x) :
    BasedDeriv E (fun y => (f y)⁻¹) (-D) x := by
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => y⁻¹) := by
    apply contMDiff_inv
  let A := (fderiv ℝ (coordMap E E (fun y : G => y⁻¹)) (unitCoord E G)).comp D
  have k : BasedDeriv E (fun y => (f y)⁻¹) A x := h.post _ hs inv_one
  have sum : D + A = 0 := by
    apply (h.mul k).diff.unique
    simpa only [mul_inv_cancel] using
      (hasFDerivAt_const (𝕜 := ℝ) (unitChart E G 1) x)
  have e : A = -D := by
    calc
      A = -D + (D + A) := (neg_add_cancel_left D A).symm
      _ = -D := by rw [sum,add_zero]
  rw [← e]
  exact k

theorem BasedDeriv.conjugate (h : BasedDeriv E f D x) (a : G) :
    BasedDeriv E (fun y => conjugateBy a (f y)) ((adj E a).comp D) x := by
  have l : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : G => a) := contMDiff_const
  have r : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : G => a⁻¹) := contMDiff_const
  have i : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (id : G → G) := contMDiff_id
  exact h.post (conjugateBy a) ((l.mul i).mul r) (by simp [conjugateBy])

theorem adj_one : adj E (1 : G) = ContinuousLinearMap.id ℝ E := by
  have h := (basedDecode E G).conjugate (1 : G)
  have e : (fun z => conjugateBy (1 : G) ((unitChart E G).symm z)) =
      (unitChart E G).symm := by
    funext z
    simp [conjugateBy]
  rw [e] at h
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun (h.diff.unique (basedDecode E G).diff) v

theorem adj_mul (a b : G) (v : E) : adj E (a * b) v = adj E a (adj E b v) := by
  have h := ((basedDecode E G).conjugate b).conjugate a
  have e : (fun z => conjugateBy a (conjugateBy b ((unitChart E G).symm z))) =
      (fun z => conjugateBy (a * b) ((unitChart E G).symm z)) := by
    funext z
    simp only [conjugateBy,mul_inv_rev,mul_assoc]
  rw [e] at h
  exact DFunLike.congr_fun (((basedDecode E G).conjugate (a * b)).diff.unique h.diff) v

theorem BasedDeriv.adjoint (h : BasedDeriv E f D x) :
    HasFDerivAt (fun y => adj E (f y)) ((tangentBracket ℝ E G).comp D) x := by
  have hd : HasFDerivAt (adjointCoord ℝ E G) (tangentBracket ℝ E G)
      (unitChart E G (f x)) := by
    rw [h.val]
    exact adjointDerivative E G
  refine (hd.comp x h.diff).congr_of_eventuallyEq ?_
  filter_upwards [h.cancel] with y hy
  change adj E (f y) = adj E ((unitChart E G).symm (unitChart E G (f y)))
  rw [hy]

theorem LeftDeriv.mul (h : LeftDeriv E f D x) (k : LeftDeriv E g B x) :
    LeftDeriv E (fun y => f y * g y) ((adj E ((g x)⁻¹)).comp D + B) x := by
  have e : (fun y => (f x * g x)⁻¹ * (f y * g y)) =
      (fun y => conjugateBy ((g x)⁻¹) ((f x)⁻¹ * f y) * ((g x)⁻¹ * g y)) := by
    funext y
    simp only [conjugateBy,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  unfold LeftDeriv
  rw [e]
  exact (h.based.conjugate ((g x)⁻¹)).mul k.based

theorem LeftDeriv.quotient (h : LeftDeriv E f D x) (k : LeftDeriv E g D x) :
    LeftDeriv E (fun y => f y * (g y)⁻¹) 0 x := by
  have e : (fun y => (f x * (g x)⁻¹)⁻¹ * (f y * (g y)⁻¹)) =
      (fun y => conjugateBy (g x) (((f x)⁻¹ * f y) * ((g x)⁻¹ * g y)⁻¹)) := by
    funext y
    simp only [conjugateBy,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
  unfold LeftDeriv
  rw [e]
  simpa only [add_neg_cancel,ContinuousLinearMap.comp_zero] using
    (h.based.mul k.based.inv).conjugate (g x)

end Operations

section Translation

variable {E G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]

private theorem moveDiff (g : G) {v : E} (hv : v ∈ (unitChart E G).target)
    (hg : g * (unitChart E G).symm v ∈ (unitChart E G).source) :
    DifferentiableAt ℝ (move E g) v := by
  have fwd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (unitChart E G)
      (unitChart E G).source := by apply contMDiffOn_chart
  have bwd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (unitChart E G).symm
      (unitChart E G).target := by apply contMDiffOn_chart_symm
  have d := bwd.contMDiffAt ((unitChart E G).open_target.mem_nhds hv)
  have c : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => g) := contMDiff_const
  have l := (c v).mul d
  have r := fwd.contMDiffAt ((unitChart E G).open_source.mem_nhds hg)
  exact (contMDiffAt_iff_contDiffAt.mp (r.comp v l)).differentiableAt (by decide)

theorem LeftDeriv.coord {f : X → G} {D : X →L[ℝ] E} {x : X}
    (h : LeftDeriv E f D x) (hs : f x ∈ (unitChart E G).source) :
    HasFDerivAt (fun y => unitChart E G (f y))
      ((fderiv ℝ (move E (f x)) (unitCoord E G)).comp D) x := by
  have d := moveDiff (f x) (unitMem E G) (by rw [decodeOne,mul_one]; exact hs)
  have dm : HasFDerivAt (move E (f x)) (fderiv ℝ (move E (f x)) (unitCoord E G))
      (unitChart E G ((f x)⁻¹ * f x)) := by
    rw [inv_mul_cancel]
    exact d.hasFDerivAt
  refine (dm.comp x h.based.diff).congr_of_eventuallyEq ?_
  filter_upwards [h.based.cancel] with y hy
  change unitChart E G (f y) = unitChart E G (f x *
    (unitChart E G).symm (unitChart E G ((f x)⁻¹ * f y)))
  rw [hy,mul_inv_cancel_left]

theorem leftOfDecode {v : X → E} {D : X →L[ℝ] E} {x : X}
    (d : HasFDerivAt v D x) (hv : v x ∈ (unitChart E G).target) :
    LeftDeriv E (fun y => (unitChart E G).symm (v y))
      ((fderiv ℝ (move E (((unitChart E G).symm (v x))⁻¹)) (v x)).comp D) x := by
  have m := moveDiff (((unitChart E G).symm (v x))⁻¹) hv (by
    rw [inv_mul_cancel]
    exact mem_chart_source E (1 : G))
  have cv := ((unitChart E G).symm.continuousAt hv).comp d.continuousAt
  exact ⟨continuousAt_const.mul cv,inv_mul_cancel _,m.hasFDerivAt.comp x d⟩

theorem frameCancel {v : E} (hv : v ∈ (unitChart E G).target) (u : E) :
    fderiv ℝ (move E (((unitChart E G).symm v)⁻¹)) v (frame E G v u) = u := by
  let e := unitChart E G
  let p := unitCoord E G
  let g := e.symm v
  have de : e.symm p = 1 := decodeOne E G
  have src : g * e.symm p ∈ e.source := by
    rw [de,mul_one]
    exact e.map_target hv
  have v0 : move E g p = v := by
    change e (g * e.symm p) = v
    rw [de,mul_one]
    exact e.right_inv hv
  have d1 := (moveDiff g (unitMem E G) src).hasFDerivAt
  have d2 : HasFDerivAt (move E g⁻¹) (fderiv ℝ (move E g⁻¹) v) (move E g p) := by
    rw [v0]
    exact (moveDiff g⁻¹ hv (by
      change g⁻¹ * g ∈ e.source
      rw [inv_mul_cancel]
      exact mem_chart_source E (1 : G))).hasFDerivAt
  have cg : ContinuousAt (fun z => g * e.symm z) p :=
    continuousAt_const.mul (e.symm.continuousAt (unitMem E G))
  have eq : (move E g⁻¹ ∘ move E g) =ᶠ[𝓝 p] id := by
    filter_upwards [cg (e.open_source.mem_nhds src),
      e.open_target.mem_nhds (unitMem E G)] with z hz ht
    change e (g⁻¹ * e.symm (e (g * e.symm z))) = z
    rw [e.left_inv hz,inv_mul_cancel_left,e.right_inv ht]
  have d := (d2.comp p d1).unique
    ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun d u

end Translation

end

end ComplexFiberBundle.Algebra.LieGroups.RealIntegration
