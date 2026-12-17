import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

/-!
Li–Sheng, arXiv:2602.13838v3, §4, proof of Proposition 4.24,
line 1767, construction of the symplectic coupling form.

The principal bundle, connection, tangent models, chart coefficients and
coupling formula are those of Lemma426. The group H denotes K and L models
its Lie algebra. Differentiating k ↦ ρ (k⁻¹) y at the identity implements
the convention using exp(-tξ).

The proof computes exterior derivatives after smooth local parametrizations.
Symmetry of second derivatives proves naturality and d² = 0. The two
coordinate directions of the parametrized action give Cartan's contraction
calculation. The product atlas is the Mathlib product atlas viewed on the
underlying normed product of the two tangent models.
-/

namespace NzLean.RelativelyKahlerFibrations.BasicHamiltonianCoupling

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic
open NzLean.RelativelyKahlerFibrations.Lemma426

section Calculus

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem diffOne {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by simp)

private theorem smoothDerivative {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

private theorem nearDiff {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  have hn : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 1 f t := by
    apply h1.eventually <;> simp
  exact hn.mono (fun _ ht => ht.differentiableAt (by simp))

private theorem constDer (x : E) (v : F) :
    HasFDerivAt (fun _ : E => v) (0 : E →L[ℝ] F) x := by
  apply hasFDerivAt_const

private theorem firstLine (x : E) (y : F) :
    HasFDerivAt (fun t : E => (t,y))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) x := by
  have hi : HasFDerivAt (fun t : E => t) (ContinuousLinearMap.id ℝ E) x :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt
  exact hi.prodMk (constDer x y)

private theorem secondLine (x : E) (y : F) :
    HasFDerivAt (fun t : F => (x,t))
      ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) y := by
  have hi : HasFDerivAt (fun t : F => t) (ContinuousLinearMap.id ℝ F) y :=
    (ContinuousLinearMap.id ℝ F).hasFDerivAt
  exact (constDer y x).prodMk hi

private theorem firstDer {f : E × F → G} {x : E} {y : F}
    (h : DifferentiableAt ℝ f (x,y)) (u : E) :
    fderiv ℝ f (x,y) (u,0) = fderiv ℝ (fun t => f (t,y)) x u := by
  exact (congrArg (fun d : E →L[ℝ] G => d u)
    (h.hasFDerivAt.comp x (firstLine x y)).fderiv).symm

private theorem secondDer {f : E × F → G} {x : E} {y : F}
    (h : DifferentiableAt ℝ f (x,y)) (v : F) :
    fderiv ℝ f (x,y) (0,v) = fderiv ℝ (fun t => f (x,t)) y v := by
  exact (congrArg (fun d : F →L[ℝ] G => d v)
    (h.hasFDerivAt.comp y (secondLine x y)).fderiv).symm

private theorem atVector {f : E → F →L[ℝ] G}
    {d : E →L[ℝ] F →L[ℝ] G} {x : E}
    (h : HasFDerivAt f d x) (v : F) :
    HasFDerivAt (fun t => f t v) (d.flip v) x := by
  simpa using h.clm_apply (constDer x v)

/-- Recover a smooth operator-valued coefficient from its joint evaluation. -/
private theorem smoothOperator {a : E → F →L[ℝ] G} {x : E}
    (h : ContDiffAt ℝ ∞ (fun z : E × F => a z.1 z.2) (x,0)) :
    ContDiffAt ℝ ∞ a x := by
  let i : F →L[ℝ] (E × F) :=
    (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
  let j : E → E × F := fun t => (t,0)
  let b : E × F → G := fun z => a z.1 z.2
  have hj : ContDiffAt ℝ ∞ j x := contDiffAt_id.prodMk contDiffAt_const
  have hb : ContDiffAt ℝ ∞ b (j x) := h
  have hi : ContDiffAt ℝ ∞ (fun _ : E => i) x := contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun t => (fderiv ℝ b (j t)).comp i) x :=
    ((smoothDerivative hb).comp x hj).clm_comp hi
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hj.continuousAt.eventually (nearDiff hb)] with t ht
  have h0 : HasFDerivAt (a t) (a t) (0 : F) := (a t).hasFDerivAt
  exact h0.unique (ht.hasFDerivAt.comp 0 (secondLine t (0 : F)))

private def skewD (a : E → E →L[ℝ] ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

private theorem skewD_apply (a : E → E →L[ℝ] ℝ) (x u v : E) :
    skewD a x u v = fderiv ℝ a x u v - fderiv ℝ a x v u := rfl

private theorem smoothSkew {a : E → E →L[ℝ] ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (u v : E) :
    ContDiffAt ℝ ∞ (fun z : E × E × E => skewD a z.1 z.2.1 z.2.2)
      (x,u,v) := by
  have h0 : ContDiffAt ℝ ∞ (fun z : E × E × E => z.1) (x,u,v) := by
    fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun z : E × E × E => z.2.1) (x,u,v) := by
    fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : E × E × E => z.2.2) (x,u,v) := by
    fun_prop
  have hd := (smoothDerivative ha).comp (x,u,v) h0
  exact ((hd.clm_apply h1).clm_apply h2).sub
    ((hd.clm_apply h2).clm_apply h1)

/-- Symmetry of the second derivative of a parametrization cancels its
contribution to the exterior derivative. -/
private theorem skewChange {f : E → F} {a : F → F →L[ℝ] ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x))
    (u v : E) :
    skewD a (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) =
      fderiv ℝ (fun t => a (f t) (fderiv ℝ f t v)) x u -
      fderiv ℝ (fun t => a (f t) (fderiv ℝ f t u)) x v := by
  have hc : HasFDerivAt (fun t => a (f t))
      ((fderiv ℝ a (f x)).comp (fderiv ℝ f x)) x :=
    (diffOne ha).hasFDerivAt.comp x (diffOne hf).hasFDerivAt
  have hd := (diffOne (smoothDerivative hf)).hasFDerivAt
  have termD (s t : E) :
      fderiv ℝ (fun z => a (f z) (fderiv ℝ f z t)) x s =
      fderiv ℝ a (f x) (fderiv ℝ f x s) (fderiv ℝ f x t) +
        a (f x) (fderiv ℝ (fderiv ℝ f) x s t) := by
    rw [(hc.clm_apply (atVector hd t)).fderiv] <;> simp [add_comm]
  have hs : ∀ s t : E, fderiv ℝ (fderiv ℝ f) x s t =
      fderiv ℝ (fderiv ℝ f) x t s :=
    hf.isSymmSndFDerivAt (by simp)
  rw [skewD_apply, termD u v, termD v u, hs u v]
  abel

/-- The cyclic coordinate identity for d² applied to a one-form. -/
private theorem skewClosed {a : E → E →L[ℝ] ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (u v w : E) :
    fderiv ℝ (fun z => skewD a z v w) x u +
    fderiv ℝ (fun z => skewD a z w u) x v +
    fderiv ℝ (fun z => skewD a z u v) x w = 0 := by
  let d := fderiv ℝ (fderiv ℝ a) x
  have hd := (diffOne (smoothDerivative ha)).hasFDerivAt
  have h (s t : E) : HasFDerivAt (fun z => skewD a z s t)
      ((d.flip s).flip t - (d.flip t).flip s) x :=
    (atVector (atVector hd s) t).sub (atVector (atVector hd t) s)
  have hs : ∀ s t : E, d s t = d t s :=
    ha.isSymmSndFDerivAt (by simp)
  rw [(h v w).fderiv, (h w u).fderiv, (h u v).fderiv]
  change d u v w - d u w v + (d v w u - d v u w) +
    (d w u v - d w v u) = 0
  rw [hs u v, hs u w, hs v w]
  abel

private theorem fixedDiff (a : E → E → E → ℝ) (x u v : E)
    (h : ContDiffAt ℝ ∞ (fun z : E × E × E => a z.1 z.2.1 z.2.2)
      (x,u,v)) : DifferentiableAt ℝ (fun z => a z u v) x := by
  let q : E × E × E → ℝ := fun z => a z.1 z.2.1 z.2.2
  let i : E → E × E × E := fun t => (t,u,v)
  have hi : ContDiffAt ℝ ∞ i x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hq : ContDiffAt ℝ ∞ q (i x) := h
  have hc : ContDiffAt ℝ ∞ (q ∘ i) x := hq.comp x hi
  change DifferentiableAt ℝ (q ∘ i) x
  exact diffOne hc

private theorem cyclicSub {a b c r s t : ℝ}
    (h : a + b + c = 0) (k : r + s + t = 0) :
    a - r + (b - s) + (c - t) = 0 := by
  calc
    _ = a + b + c - (r + s + t) := by abel
    _ = 0 := by rw [h, k, sub_self]

end Calculus

section Coordinates

variable (D : Type) [TopologicalSpace D]
  {X : Type} [TopologicalSpace X] [ChartedSpace D X]

private def ctr (p : X) : D := (chartAt D p) p

private def back (p : X) : D → X := (chartAt D p).symm

private def coord {W : Type} (f : W → X) (x t : W) : D :=
  (chartAt D (f x)) (f t)

end Coordinates

section Differential

variable {E F T V P Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace Y] [ChartedSpace V Y]

private theorem center_mem (p : P) : ctr T p ∈ (chartAt T p).target :=
  (chartAt T p).map_source (mem_chart_source T p)

private theorem back_center (p : P) : back T p (ctr T p) = p :=
  (chartAt T p).left_inv (mem_chart_source T p)

private theorem smoothInCharts {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {f : X → P} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) :
    ContDiffAt ℝ ∞ (fun z : E => coord T f x (back E x z)) (ctr E x) := by
  have h := (contMDiffAt_iff.mp hf).2
  change ContDiffWithinAt ℝ ∞ (fun z : E => coord T f x (back E x z))
    (Set.range (id : E → E)) (ctr E x) at h
  rw [Set.range_id, contDiffWithinAt_univ] at h
  exact h

private theorem derivativeInCharts {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {f : X → P} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,T) f x) :
    tangentD ℝ E T f x =
      fderiv ℝ (fun z : E => coord T f x (back E x z)) (ctr E x) := by
  unfold tangentD mfderiv
  rw [ite_eq_left hf]
  change fderivWithin ℝ (fun z : E => coord T f x (back E x z))
    (Set.range (id : E → E)) (ctr E x) = _
  rw [Set.range_id, fderivWithin_univ]

private theorem coordSmooth {f : E → P} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) :
    ContDiffAt ℝ ∞ (coord T f x) x :=
  smoothInCharts hf

private theorem sourceD {f : E → P} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,T) f x) :
    tangentD ℝ E T f x = fderiv ℝ (coord T f x) x :=
  derivativeInCharts hf

private theorem modelD {f : E → F} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x) :
    tangentD ℝ E F f x = fderiv ℝ f x :=
  sourceD hf

private theorem liftDiff {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x :=
  mdifferentiableAt_iff_differentiableAt.mpr hf

private theorem liftSmooth {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x :=
  contMDiffAt_iff_contDiffAt.mpr hf

private theorem chainD {g : P → Y} {f : E → P} {x : E}
    (hg : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,V) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,T) f x) (u : E) :
    tangentD ℝ E V (fun t => g (f t)) x u =
      tangentD ℝ T V g (f x) (tangentD ℝ E T f x u) := by
  exact congrArg (fun d : E →L[ℝ] V => d u)
    (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

private theorem alongD {f : F → P} {g : E → F} {g' : E →L[ℝ] F} {x : E}
    (hg : HasFDerivAt g g' x)
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,T) ∞ f (g x)) (u : E) :
    tangentD ℝ E T (fun t => f (g t)) x u =
      tangentD ℝ F T f (g x) (g' u) := by
  have hm := liftDiff hg.differentiableAt
  have he : tangentD ℝ E F g x = g' := (modelD hm).trans hg.fderiv
  rw [chainD (hf.mdifferentiableAt (by simp)) hm u, he]

/-- The differential of a pair is computed in the actual product atlas.
The source may itself be a manifold, in particular the acting Lie group. -/
private theorem pairD {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {f : X → P} {g : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g x) (u : E) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    tangentD ℝ E (T × V) (fun t => (f t,g t)) x u =
      (tangentD ℝ E T f x u,tangentD ℝ E V g x u) := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  change tangentD ℝ E (T × V) (fun t => (f t,g t)) x u =
    (tangentD ℝ E T f x u,tangentD ℝ E V g x u)
  have h1 := smoothInCharts hf
  have h2 := smoothInCharts hg
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T × V) ∞ (fun t => (f t,g t)) x := by
    apply contMDiffAt_iff.mpr
    refine ⟨hf.continuousAt.prodMk hg.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z : E => (coord T f x (back E x z),coord V g x (back E x z)))
      (Set.range (id : E → E)) (ctr E x)
    rw [Set.range_id, contDiffWithinAt_univ]
    exact h1.prodMk h2
  rw [derivativeInCharts (h.mdifferentiableAt (by simp)),
    derivativeInCharts (hf.mdifferentiableAt (by simp)),
    derivativeInCharts (hg.mdifferentiableAt (by simp))]
  exact congrArg (fun d : E →L[ℝ] (T × V) => d u)
    ((diffOne h1).hasFDerivAt.prodMk (diffOne h2).hasFDerivAt).fderiv

variable [IsManifold 𝓘(ℝ,T) ∞ P] [IsManifold 𝓘(ℝ,V) ∞ Y]

private theorem backSmooth (p : P) {z : T} (hz : z ∈ (chartAt T p).target) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (back T p) z := by
  change ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (chartAt T p).symm z
  refine ContMDiffOn.contMDiffAt ?_ ((chartAt T p).open_target.mem_nhds hz)
  apply contMDiffOn_chart_symm

private theorem backD (p : P) (u : T) :
    tangentD ℝ T T (back T p) (ctr T p) u = u := by
  have hm := (backSmooth p (center_mem (T := T) p)).mdifferentiableAt (by simp)
  have he : coord T (back T p) (ctr T p) =ᶠ[𝓝 (ctr T p)] (id : T → T) := by
    filter_upwards [(chartAt T p).open_target.mem_nhds (center_mem (T := T) p)]
      with z hz
    change (chartAt T (back T p (ctr T p))) (back T p z) = z
    rw [back_center]
    exact (chartAt T p).right_inv hz
  rw [sourceD hm, he.fderiv_eq, fderiv_id] <;> rfl

/-- Express the differential of a plot in a fixed target chart near its center. -/
private theorem coordRule {f : E → P} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (coord T f x) t ∧
      back T (f x) (coord T f x t) = f t ∧
      ∀ u : E, tangentD ℝ T T (back T (f x)) (coord T f x t)
        (fderiv ℝ (coord T f x) t u) = tangentD ℝ E T f t u := by
  have hn : f ⁻¹' (chartAt T (f x)).source ∈ 𝓝 x :=
    hf.continuousAt ((chartAt T (f x)).open_source.mem_nhds
      (mem_chart_source T (f x)))
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp hn
  filter_upwards [ho.mem_nhds hx, nearDiff (coordSmooth hf)] with t ht hd
  have hmem : f t ∈ (chartAt T (f x)).source := hs ht
  refine ⟨hd, (chartAt T (f x)).left_inv hmem, ?_⟩
  have he : f =ᶠ[𝓝 t] (back T (f x) ∘ coord T f x) := by
    filter_upwards [ho.mem_nhds ht] with z hz
    have hz' : f z ∈ (chartAt T (f x)).source := hs hz
    exact ((chartAt T (f x)).left_inv hz').symm
  have hb : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) (back T (f x))
      (coord T f x t) :=
    (backSmooth (f x) ((chartAt T (f x)).map_source hmem)).mdifferentiableAt
      (by simp)
  have hm := liftDiff hd
  have hcomp := hb.hasMFDerivAt.comp t hm.hasMFDerivAt
  have hc : tangentD ℝ E T f t =
      (tangentD ℝ T T (back T (f x)) (coord T f x t)).comp
        (tangentD ℝ E T (coord T f x) t) := by
    exact (hcomp.congr_of_eventuallyEq he).mfderiv
  rw [modelD hm] at hc
  intro u
  exact (congrArg (fun d : E →L[ℝ] T => d u) hc).symm

private theorem throughProjection (j : E →L[ℝ] T) (p : P) {x : E}
    (hx : j x ∈ (chartAt T p).target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ (fun t => back T p (j t)) x ∧
    ∀ u : E, tangentD ℝ E T (fun t => back T p (j t)) x u =
      tangentD ℝ T T (back T p) (j x) (j u) := by
  have hj : ContDiffAt ℝ ∞ (fun t => j t) x := j.contDiff.contDiffAt
  exact ⟨(backSmooth p hx).comp x (liftSmooth hj),
    fun u => alongD (f := back T p) j.hasFDerivAt (backSmooth p hx) u⟩

private theorem chartTest (p : P) (y : Y) :
    ∃ (f : T × V → P) (g : T × V → Y) (x : T × V),
      f x = p ∧ g x = y ∧
      (∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,T × V) 𝓘(ℝ,T) ∞ f t) ∧
      ContMDiffAt 𝓘(ℝ,T × V) 𝓘(ℝ,V) ∞ g x ∧
      (∀ u : T × V, tangentD ℝ (T × V) T f x u = u.1) ∧
      ∀ u : T × V, tangentD ℝ (T × V) V g x u = u.2 := by
  let x := (ctr T p,ctr V y)
  let s := (chartAt T p).target ×ˢ (chartAt V y).target
  have hs : IsOpen s := (chartAt T p).open_target.prod (chartAt V y).open_target
  have hx : x ∈ s := ⟨center_mem p,center_mem y⟩
  have hp := throughProjection (x := x) (ContinuousLinearMap.fst ℝ T V) p hx.1
  have hy := throughProjection (x := x) (ContinuousLinearMap.snd ℝ T V) y hx.2
  refine ⟨fun z => back T p z.1, fun z => back V y z.2, x,
    back_center (T := T) p, back_center (T := V) y, ?_, hy.1, ?_, ?_⟩
  · filter_upwards [hs.mem_nhds hx] with t ht
    exact (throughProjection (x := t) (ContinuousLinearMap.fst ℝ T V) p ht.1).1
  · intro u
    exact (hp.2 u).trans (backD p u.1)
  · intro u
    exact (hy.2 u).trans (backD y u.2)

end Differential

section Coupling

variable {B L T V E S H P Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {π : PrincipalAtlas ℝ B L T S H P}

private def chartA (A : PrincipalConnection π) (p : P) (z : T) :
    T →L[ℝ] L :=
  (A.form (back T p z)).comp (tangentD ℝ T T (back T p) z)

/-- The coefficient of α = ⟨μ,A⟩ in a product chart. -/
private def localOne (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (p : P) (y : Y) (z : T × V) : (T × V) →L[ℝ] ℝ :=
  (μ (back V y z.2)).comp
    ((chartA A p z.1).comp (ContinuousLinearMap.fst ℝ T V))

private def total (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (z : P × Y) : Form (T × V) :=
  let r := ContinuousLinearMap.snd ℝ T V
  (((η z.2).comp r).flip.comp r).flip -
    skewD (localOne A μ z.1 z.2) (ctr T z.1,ctr V z.2)

private theorem total_apply (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (p : P) (y : Y) (u v : T × V) :
    total A μ η (p,y) u v = η y u.2 v.2 -
      skewD (localOne A μ p y) (ctr T p,ctr V y) u v := rfl

/-- Evaluation of the pullback of α on a fixed parameter-space vector. -/
private def applied (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (f : E → P) (g : E → Y) (v t : E) : ℝ :=
  μ (g t) (A.form (f t) (tangentD ℝ E T f t v))

variable [IsManifold 𝓘(ℝ,T) ∞ P] [IsManifold 𝓘(ℝ,V) ∞ Y]

private theorem localSmooth (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ) (p : P) (y : Y) :
    ContDiffAt ℝ ∞ (localOne A μ p y) (ctr T p,ctr V y) := by
  have ha : ContDiffAt ℝ ∞ (chartA A p) (ctr T p) :=
    smoothOperator (a := chartA A p) (x := ctr T p) (A.smoothForm p 0)
  have hm : ContDiffAt ℝ ∞ (fun z => μ (back V y z)) (ctr V y) :=
    coordSmooth ((hμ _).comp _ (backSmooth y (center_mem (T := V) y)))
  let c := (ctr T p,ctr V y)
  have h1 : ContDiffAt ℝ ∞ (fun z : T × V => z.1) c := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : T × V => z.2) c := by fun_prop
  have hp : ContDiffAt ℝ ∞
      (fun _ : T × V => ContinuousLinearMap.fst ℝ T V) c := contDiffAt_const
  exact (hm.comp c h2).clm_comp ((ha.comp c h1).clm_comp hp)

/-- The two partial derivatives in Lemma426 give the full derivative of α. -/
private theorem variationEq (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (p : P) (y : Y)
    (h : ContDiffAt ℝ ∞ (localOne A μ p y) (ctr T p,ctr V y))
    (a b : T × V) :
    productVariation (fun (z : P × Y) (v : T × V) => μ z.2 (A.form z.1 v.1))
      p y a b = fderiv ℝ (localOne A μ p y) (ctr T p,ctr V y) a b := by
  let f : T × V → ℝ := fun z => localOne A μ p y z b
  have hd : HasFDerivAt f
      ((fderiv ℝ (localOne A μ p y) (ctr T p,ctr V y)).flip b)
      (ctr T p,ctr V y) := atVector (diffOne h).hasFDerivAt b
  have e1 : (fun t : T => f (t,ctr V y)) =
      (fun t : T => μ y (A.form (back T p t)
        (tangentD ℝ T T (back T p) t b.1))) := by
    funext t
    change μ (back V y (ctr V y)) (A.form (back T p t)
      (tangentD ℝ T T (back T p) t b.1)) = _
    rw [back_center]
  have e2 : (fun t : V => f (ctr T p,t)) =
      (fun t : V => μ (back V y t) (A.form p b.1)) := by
    funext t
    change μ (back V y t) (A.form (back T p (ctr T p))
      (tangentD ℝ T T (back T p) (ctr T p) b.1)) = _
    rw [back_center, backD]
  have hadd : (a.1,(0 : V)) + ((0 : T),a.2) = a := by
    exact Prod.ext (add_zero _) (zero_add _)
  change fderiv ℝ (fun t : T => μ y (A.form (back T p t)
      (tangentD ℝ T T (back T p) t b.1))) (ctr T p) a.1 +
    fderiv ℝ (fun t : V => μ (back V y t) (A.form p b.1)) (ctr V y) a.2 = _
  rw [← e1, ← e2, ← firstDer hd.differentiableAt a.1,
    ← secondDer hd.differentiableAt a.2, ← map_add, hadd, hd.fderiv] <;> rfl

private theorem total_formula (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (p : P) (y : Y) (u v : T × V) :
    total A μ η (p,y) u v = symplecticCoupling A.form μ η p y u v := by
  have ha := localSmooth A μ hμ p y
  rw [total_apply, skewD_apply]
  unfold symplecticCoupling productExterior
  rw [variationEq A μ p y ha u v, variationEq A μ p y ha v u]

/-- Pullback of the coupling form to a smooth plot, using the manifold
components of its differential. -/
private theorem onPlot (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    {f : E → P} {g : E → Y} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g x) :
    (∀ v : E, ContDiffAt ℝ ∞ (applied A μ f g v) x) ∧
    ∀ u v : E, total A μ η (f x,g x)
      (tangentD ℝ E T f x u,tangentD ℝ E V g x u)
      (tangentD ℝ E T f x v,tangentD ℝ E V g x v) =
      η (g x) (tangentD ℝ E V g x u) (tangentD ℝ E V g x v) -
        (fderiv ℝ (applied A μ f g v) x u -
         fderiv ℝ (applied A μ f g u) x v) := by
  let c : E → T × V := fun t => (coord T f x t,coord V g x t)
  have hp := coordSmooth hf
  have hy := coordSmooth hg
  have hc : ContDiffAt ℝ ∞ c x := hp.prodMk hy
  have ha : ContDiffAt ℝ ∞ (localOne A μ (f x) (g x)) (c x) :=
    localSmooth A μ hμ (f x) (g x)
  have dc (t : E) (ht : DifferentiableAt ℝ (coord T f x) t)
      (hs : DifferentiableAt ℝ (coord V g x) t) :
      fderiv ℝ c t = (fderiv ℝ (coord T f x) t).prod
        (fderiv ℝ (coord V g x) t) :=
    (ht.hasFDerivAt.prodMk hs.hasFDerivAt).fderiv
  have dc0 (u : E) : fderiv ℝ c x u =
      (tangentD ℝ E T f x u,tangentD ℝ E V g x u) := by
    rw [dc x (diffOne hp) (diffOne hy), sourceD (hf.mdifferentiableAt (by simp)),
      sourceD (hg.mdifferentiableAt (by simp))] <;> rfl
  have he (v : E) : applied A μ f g v =ᶠ[𝓝 x]
      (fun t => localOne A μ (f x) (g x) (c t) (fderiv ℝ c t v)) := by
    filter_upwards [coordRule hf, coordRule hg] with t ht hs
    rw [dc t ht.1 hs.1]
    change μ (g t) (A.form (f t) (tangentD ℝ E T f t v)) =
      μ (back V (g x) (coord V g x t))
        (A.form (back T (f x) (coord T f x t))
          (tangentD ℝ T T (back T (f x)) (coord T f x t)
            (fderiv ℝ (coord T f x) t v)))
    rw [ht.2.1, hs.2.1, ht.2.2 v]
  constructor
  · intro v
    have hv : ContDiffAt ℝ ∞ (fun _ : E => v) x := contDiffAt_const
    exact ((ha.comp x hc).clm_apply ((smoothDerivative hc).clm_apply hv)).congr_of_eventuallyEq
      (he v)
  · intro u v
    rw [total_apply, (he v).fderiv_eq, (he u).fderiv_eq,
      ← skewChange hc ha u v, dc0 u, dc0 v] <;> rfl

/-- The chart coefficients agree on a neighborhood, which permits taking
one more derivative in the proof of closedness. -/
private theorem chartLaw (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (p : P) (y : Y) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    ∀ᶠ z in 𝓝 (ctr T p,ctr V y), ∀ u v : T × V,
      twoCoefficient (total A μ η) (p,y) z u v =
        twoCoefficient η y z.2 u.2 v.2 - skewD (localOne A μ p y) z u v := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  change ∀ᶠ z in 𝓝 (ctr T p,ctr V y), ∀ u v : T × V,
    twoCoefficient (total A μ η) (p,y) z u v =
      twoCoefficient η y z.2 u.2 v.2 - skewD (localOne A μ p y) z u v
  let f : T × V → P := fun t => back T p t.1
  let g : T × V → Y := fun t => back V y t.2
  let s := (chartAt T p).target ×ˢ (chartAt V y).target
  have hs : IsOpen s := (chartAt T p).open_target.prod (chartAt V y).open_target
  have hx : (ctr T p,ctr V y) ∈ s := ⟨center_mem p,center_mem y⟩
  have hp (z : T × V) (hz : z ∈ s) :
      ContMDiffAt 𝓘(ℝ,T × V) 𝓘(ℝ,T) ∞ f z ∧
      ∀ u : T × V, tangentD ℝ (T × V) T f z u =
        tangentD ℝ T T (back T p) z.1 u.1 :=
    throughProjection (x := z) (ContinuousLinearMap.fst ℝ T V) p hz.1
  have hy (z : T × V) (hz : z ∈ s) :
      ContMDiffAt 𝓘(ℝ,T × V) 𝓘(ℝ,V) ∞ g z ∧
      ∀ u : T × V, tangentD ℝ (T × V) V g z u =
        tangentD ℝ V V (back V y) z.2 u.2 :=
    throughProjection (x := z) (ContinuousLinearMap.snd ℝ T V) y hz.2
  filter_upwards [hs.mem_nhds hx, nearDiff (localSmooth A μ hμ p y)] with z hz hd
  have he (u : T × V) : applied A μ f g u =ᶠ[𝓝 z]
      (fun w => localOne A μ p y w u) := by
    filter_upwards [hs.mem_nhds hz] with w hw
    unfold applied
    rw [(hp w hw).2 u] <;> rfl
  intro u v
  change total A μ η (f z,g z)
      (tangentD ℝ (T × V) (T × V) (fun t => (f t,g t)) z u)
      (tangentD ℝ (T × V) (T × V) (fun t => (f t,g t)) z v) =
    η (g z) (tangentD ℝ V V (back V y) z.2 u.2)
      (tangentD ℝ V V (back V y) z.2 v.2) - skewD (localOne A μ p y) z u v
  have hf := (hp z hz).1
  have hg := (hy z hz).1
  have hpair (a : T × V) :
      tangentD ℝ (T × V) (T × V) (fun t => (f t,g t)) z a =
        (tangentD ℝ (T × V) T f z a,tangentD ℝ (T × V) V g z a) :=
    pairD hf hg a
  rw [hpair u, hpair v, (onPlot A μ η hμ hf hg).2 u v,
    (he v).fderiv_eq, (he u).fderiv_eq, (atVector hd.hasFDerivAt v).fderiv,
    (atVector hd.hasFDerivAt u).fderiv, (hy z hz).2 u, (hy z hz).2 v] <;> rfl

/-- In a product chart the first summand is the pullback of the fiber
form by the second projection. The second summand is an exterior derivative.
Their cyclic derivatives vanish by closedness of η and symmetry of the
second derivative of the coefficient of α. -/
private theorem total_closed (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (hη : SmoothClosed η) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    SmoothClosed (total A μ η) := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  change SmoothClosed (total A μ η)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,y⟩ u
    rw [total_apply, skewD_apply, hη.1, sub_self, sub_zero]
  · rintro ⟨p,y⟩ u v
    let c := (ctr T p,ctr V y)
    let fiberArgs : (T × V) × (T × V) × (T × V) → V × V × V :=
      fun z => (z.1.2,z.2.1.2,z.2.2.2)
    let fiberEval : V × V × V → ℝ :=
      fun z => twoCoefficient η y z.1 z.2.1 z.2.2
    have hproj : ContDiffAt ℝ ∞ fiberArgs (c,u,v) := by
      unfold fiberArgs
      fun_prop
    have hcoef : ContDiffAt ℝ ∞ fiberEval (fiberArgs (c,u,v)) :=
      hη.2.1 y u.2 v.2
    have hpull : ContDiffAt ℝ ∞ (fiberEval ∘ fiberArgs) (c,u,v) :=
      hcoef.comp (c,u,v) hproj
    have hc := hpull.sub (smoothSkew (localSmooth A μ hμ p y) u v)
    change ContDiffAt ℝ ∞
      (fun z : (T × V) × (T × V) × (T × V) =>
        twoCoefficient (total A μ η) (p,y) z.1 z.2.1 z.2.2) (c,u,v)
    refine hc.congr_of_eventuallyEq ?_
    have hfst : ContinuousAt
        (fun z : (T × V) × (T × V) × (T × V) => z.1) (c,u,v) :=
      continuous_fst.continuousAt
    have hl : ∀ᶠ z in 𝓝 c, ∀ a b : T × V,
        twoCoefficient (total A μ η) (p,y) z a b =
          twoCoefficient η y z.2 a.2 b.2 - skewD (localOne A μ p y) z a b :=
      chartLaw A μ η hμ p y
    filter_upwards [hfst.eventually hl] with z hz
    exact hz z.2.1 z.2.2
  · rintro ⟨p,y⟩ u v w
    let c : T × V := (ctr T p,ctr V y)
    let l : (T × V) → (T × V) →L[ℝ] ℝ := localOne (V := V) A μ p y
    have ha : ContDiffAt ℝ ∞ l c := localSmooth A μ hμ p y
    have hl : ∀ᶠ z in 𝓝 c, ∀ a b : T × V,
        twoCoefficient (total A μ η) (p,y) z a b =
          twoCoefficient η y z.2 a.2 b.2 - skewD l z a b :=
      chartLaw A μ η hμ p y
    have hd (a b d : T × V) :
        fderiv ℝ (fun t => twoCoefficient (total A μ η) (p,y) t b d) c a =
        fderiv ℝ (fun t => twoCoefficient η y t b.2 d.2) (ctr V y) a.2 -
        fderiv ℝ (fun t => skewD l t b d) c a := by
      have he : (fun t : T × V => twoCoefficient (total A μ η) (p,y) t b d) =ᶠ[𝓝 c]
          (fun t : T × V => twoCoefficient η y t.2 b.2 d.2 - skewD l t b d) := by
        filter_upwards [hl] with z hz
        exact hz b d
      let pr := ContinuousLinearMap.snd ℝ T V
      let fY : V → ℝ := fun t => twoCoefficient η y t b.2 d.2
      have h1 : DifferentiableAt ℝ fY (pr c) :=
        fixedDiff (twoCoefficient η y) (ctr V y) b.2 d.2
          (hη.2.1 y b.2 d.2)
      have h2 : DifferentiableAt ℝ (fun z => skewD l z b d) c :=
        fixedDiff (fun z r s => skewD l z r s) c b d (smoothSkew ha b d)
      have h3 : HasFDerivAt (fY ∘ pr)
          ((fderiv ℝ fY (pr c)).comp pr) c :=
        h1.hasFDerivAt.comp c pr.hasFDerivAt
      rw [he.fderiv_eq]
      exact congrArg (fun D : (T × V) →L[ℝ] ℝ => D a)
        (h3.sub h2.hasFDerivAt).fderiv
    change fderiv ℝ (fun t => twoCoefficient (total A μ η) (p,y) t v w) c u +
      fderiv ℝ (fun t => twoCoefficient (total A μ η) (p,y) t w u) c v +
      fderiv ℝ (fun t => twoCoefficient (total A μ η) (p,y) t u v) c w = 0
    rw [hd u v w, hd v w u, hd w u v]
    exact cyclicSub (hη.2.2 y u.2 v.2 w.2) (skewClosed ha u v w)

variable [LieGroup 𝓘(ℝ,L) ∞ H]

private def shift (R : P × H → P) (k : H) (f : E → P) (t : E) : P :=
  R (f t,k)

private def sweep (R : P × H → P) (f : E → P) (z : E × L) : P :=
  R (f z.1,back L (1 : H) z.2)

private theorem fixedReg {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    (k : H) (p : P) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (fun q : P => R (q,k)) p := by
  have hi : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (fun q : P => q) p := by
    apply contMDiffAt_id
  have hk : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞ (fun _ : P => k) p := by
    apply contMDiffAt_const
  exact (hR (p,k)).comp p (hi.prodMk hk)

private theorem orbitReg {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    (p : P) (k : H) :
    ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ (fun r : H => R (p,r)) k := by
  have hi : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun r : H => r) k := by
    apply contMDiffAt_id
  have hp : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ (fun _ : H => p) k := by
    apply contMDiffAt_const
  exact (hR (p,k)).comp k (hp.prodMk hi)

private theorem shiftData {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    (k : H) {f : E → P} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ (shift R k f) x ∧
    ∀ u : E, tangentD ℝ E T (shift R k f) x u =
      tangentD ℝ T T (fun q : P => R (q,k)) (f x) (tangentD ℝ E T f x u) := by
  have hr := fixedReg hR k (f x)
  exact ⟨hr.comp x hf, fun u => chainD (hr.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) u⟩

private theorem sweepSmooth {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    {f : E → P} {x : E} {w : L}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x)
    (hw : w ∈ (chartAt L (1 : H)).target) :
    ContMDiffAt 𝓘(ℝ,E × L) 𝓘(ℝ,T) ∞ (sweep R f) (x,w) := by
  have h1 : ContDiffAt ℝ ∞ (fun z : E × L => z.1) (x,w) := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : E × L => z.2) (x,w) := by fun_prop
  exact (hR _).comp (x,w) ((hf.comp (x,w) (liftSmooth h1)).prodMk
    ((backSmooth (1 : H) hw).comp (x,w) (liftSmooth h2)))

private theorem sweepFirst {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    {f : E → P} {x : E} {w : L}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x)
    (hw : w ∈ (chartAt L (1 : H)).target) (u : E) :
    tangentD ℝ (E × L) T (sweep R f) (x,w) (u,0) =
      tangentD ℝ E T (shift R (back L (1 : H) w) f) x u := by
  exact (alongD (f := sweep R f) (firstLine x w) (sweepSmooth hR hf hw) u).symm

private theorem sweepOne {R : P × H → P} (h1 : ∀ p : P, R (p,1) = p)
    (f : E → P) (x : E) :
    sweep R f (x,ctr L (1 : H)) = f x := by
  change R (f x,back L (1 : H) (ctr L (1 : H))) = f x
  rw [back_center, h1]

private theorem sweepIdentityD {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    (h1 : ∀ p : P, R (p,1) = p) {f : E → P} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) (u : E) :
    tangentD ℝ (E × L) T (sweep R f) (x,ctr L (1 : H)) (u,0) =
      tangentD ℝ E T f x u := by
  rw [sweepFirst hR hf (center_mem (T := L) (1 : H)) u, back_center]
  have he : shift R 1 f = f := funext (fun z => h1 (f z))
  rw [he]

private theorem sweepSecond {R : P × H → P}
    (hR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,L))) 𝓘(ℝ,T) ∞ R)
    {f : E → P} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) (ξ : L) :
    tangentD ℝ (E × L) T (sweep R f) (x,ctr L (1 : H)) (0,ξ) =
      tangentD ℝ L T (fun k : H => R (f x,k)) 1 ξ := by
  have hc := center_mem (T := L) (1 : H)
  have h := alongD (f := sweep R f) (secondLine x (ctr L (1 : H)))
    (sweepSmooth hR hf hc) ξ
  have hb := (backSmooth (1 : H) hc).mdifferentiableAt (by simp)
  have hr := (orbitReg hR (f x) (back L (1 : H) (ctr L (1 : H)))).mdifferentiableAt
    (by simp)
  have he := chainD hr hb ξ
  rw [back_center, backD] at he
  exact h.symm.trans he

/-- Coadjoint equivariance cancels the adjoint transformation of A. -/
private theorem alphaFixed (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (R : Y × H → Y)
    (he : ∀ (k : H) (y : Y) (ξ : L),
      μ (R (y,k)) (tangentD ℝ L L (fun h : H => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    {f : E → P} (g : E → Y) {x : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f x) (k : H) (u : E) :
    applied A μ (shift π.act k f) (shift R k g) u x = applied A μ f g u x := by
  unfold applied
  rw [(shiftData π.regularAct k hf).2 u]
  change μ (R (g x,k)) (A.form (π.act (f x,k))
    (tangentD ℝ T T (fun p : P => π.act (p,k)) (f x) (tangentD ℝ E T f x u))) = _
  rw [A.formEquivariant]
  exact he k (g x) _

private theorem invariantPlot (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (R : Y × H → Y)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (hR : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞ R)
    (he : ∀ (k : H) (y : Y) (ξ : L),
      μ (R (y,k)) (tangentD ℝ L L (fun h : H => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (hp : ∀ (k : H) (y : Y) (a b : V),
      η (R (y,k)) (tangentD ℝ V V (fun z : Y => R (z,k)) y a)
        (tangentD ℝ V V (fun z : Y => R (z,k)) y b) = η y a b)
    {f : E → P} {g : E → Y} {x : E}
    (hf : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f t)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g x) (k : H) (a b : E) :
    total A μ η (π.act (f x,k),R (g x,k))
      (tangentD ℝ T T (fun p : P => π.act (p,k)) (f x) (tangentD ℝ E T f x a),
       tangentD ℝ V V (fun y : Y => R (y,k)) (g x) (tangentD ℝ E V g x a))
      (tangentD ℝ T T (fun p : P => π.act (p,k)) (f x) (tangentD ℝ E T f x b),
       tangentD ℝ V V (fun y : Y => R (y,k)) (g x) (tangentD ℝ E V g x b)) =
    total A μ η (f x,g x)
      (tangentD ℝ E T f x a,tangentD ℝ E V g x a)
      (tangentD ℝ E T f x b,tangentD ℝ E V g x b) := by
  have hfx := hf.self_of_nhds
  have h1 := shiftData π.regularAct k hfx
  have h2 := shiftData hR k hg
  have eq (v : E) : applied A μ (shift π.act k f) (shift R k g) v =ᶠ[𝓝 x]
      applied A μ f g v := by
    filter_upwards [hf] with t ht
    exact alphaFixed A μ R he g ht k v
  have h := (onPlot A μ η hμ h1.1 h2.1).2 a b
  rw [h1.2 a, h1.2 b, h2.2 a, h2.2 b,
    (eq b).fderiv_eq, (eq a).fderiv_eq] at h
  unfold shift at h
  rw [hp] at h
  exact h.trans ((onPlot A μ η hμ hfx hg).2 a b).symm

/-- Cartan's calculation in a smooth family. The orbit derivative of α
on transported vectors vanishes by invariance. In the other direction
one differentiates the reproduction identity α(Zξ) = ⟨μ,ξ⟩. -/
private theorem horizontalPlot (A : PrincipalConnection π) (μ : Y → L →L[ℝ] ℝ)
    (η : Y → Form V) (R : Y × H → Y)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (hR : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞ R)
    (hR1 : ∀ y : Y, R (y,1) = y)
    (he : ∀ (k : H) (y : Y) (ξ : L),
      μ (R (y,k)) (tangentD ℝ L L (fun h : H => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (hm : ∀ (y : Y) (ξ : L) (v : V),
      tangentD ℝ V ℝ (fun z => μ z ξ) y v =
        - (η y (tangentD ℝ L V (fun k : H => R (y,k)) 1 ξ) v))
    {f : E → P} {g : E → Y} {x : E}
    (hf : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f t)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g x) (ξ : L) (a : E) :
    total A μ η (f x,g x)
      (tangentD ℝ L T (fun k : H => π.act (f x,k)) 1 ξ,
       tangentD ℝ L V (fun k : H => R (g x,k)) 1 ξ)
      (tangentD ℝ E T f x a,tangentD ℝ E V g x a) = 0 := by
  have hfx := hf.self_of_nhds
  have hc := center_mem (T := L) (1 : H)
  have hF := sweepSmooth π.regularAct hfx hc
  have hG := sweepSmooth hR hg hc
  have hplot := onPlot A μ η hμ hF hG
  have hfixed : (fun w : L => applied A μ (sweep π.act f) (sweep R g)
      (a,0) (x,w)) =ᶠ[𝓝 (ctr L (1 : H))]
      (fun _ => applied A μ f g a x) := by
    filter_upwards [(chartAt L (1 : H)).open_target.mem_nhds hc] with w hw
    unfold applied
    rw [sweepFirst π.regularAct hfx hw a]
    exact alphaFixed A μ R he g hfx (back L (1 : H) w) a
  have hzero : fderiv ℝ (applied A μ (sweep π.act f) (sweep R g) (a,0))
      (x,ctr L (1 : H)) (0,ξ) = 0 := by
    rw [secondDer (diffOne (hplot.1 (a,0))) ξ, hfixed.fderiv_eq]
    simp
  have hrepro : (fun t : E => applied A μ (sweep π.act f) (sweep R g)
      (0,ξ) (t,ctr L (1 : H))) =ᶠ[𝓝 x] (fun t => μ (g t) ξ) := by
    filter_upwards [hf] with t ht
    unfold applied
    rw [sweepSecond π.regularAct ht ξ, sweepOne π.rightOne,
      sweepOne hR1, A.reproduces]
  have hmoment : fderiv ℝ (applied A μ (sweep π.act f) (sweep R g) (0,ξ))
      (x,ctr L (1 : H)) (a,0) =
      - (η (g x) (tangentD ℝ L V (fun k : H => R (g x,k)) 1 ξ)
        (tangentD ℝ E V g x a)) := by
    rw [firstDer (diffOne (hplot.1 (0,ξ))) a, hrepro.fderiv_eq]
    have hi : HasFDerivAt (fun l : L →L[ℝ] ℝ => l)
        (ContinuousLinearMap.id ℝ (L →L[ℝ] ℝ)) (μ (g x)) :=
      (ContinuousLinearMap.id ℝ (L →L[ℝ] ℝ)).hasFDerivAt
    have dm : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun y => μ y ξ) (g x) :=
      (liftDiff (atVector hi ξ).differentiableAt).comp (g x)
        ((hμ (g x)).mdifferentiableAt (by simp))
    have dg := hg.mdifferentiableAt (by simp)
    have de : tangentD ℝ E ℝ (fun t => μ (g t) ξ) x =
        fderiv ℝ (fun t => μ (g t) ξ) x := modelD (dm.comp x dg)
    rw [← de]
    exact (chainD dm dg a).trans (hm (g x) ξ _)
  have h := hplot.2 (0,ξ) (a,0)
  rw [hzero, hmoment, sweepSecond π.regularAct hfx ξ, sweepSecond hR hg ξ,
    sweepIdentityD π.regularAct π.rightOne hfx a,
    sweepIdentityD hR hR1 hg a, sweepOne π.rightOne, sweepOne hR1] at h
  simpa only [sub_neg_eq_add, zero_add, sub_self] using h

/-- Closedness and basicness of the Hamiltonian coupling form in the proof
of Proposition 4.24. The Kähler structure is expressed by its positive,
J-invariant, smooth closed real two-form. The holomorphic action preserves
this form. The final equation annihilates the image of the differential
of the diagonal orbit map, hence every tangent vector to an orbit.
The assertion is the step upstairs on the product before descent. -/
theorem closed_and_basic
    [IsManifold 𝓘(ℝ,B) ∞ S]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [IsManifold 𝓘(ℂ,V) ∞ Y]
    (A : PrincipalConnection π)
    (ρ : H → Y → Y)
    (actOne : ∀ y : Y, ρ 1 y = y)
    (_actMul : ∀ (k l : H) (y : Y), ρ (k * l) y = ρ k (ρ l y))
    (actSmooth : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞
      (fun z : Y × H => ρ (z.2⁻¹) z.1))
    (_actHol : ∀ k : H, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (ρ k))
    (η : Y → Form V) (hη : SmoothClosed η)
    (_type11 : ∀ (y : Y) (u v : V),
      η y (Complex.I • u) (Complex.I • v) = η y u v)
    (_positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < η y u (Complex.I • u))
    (preserves : ∀ (k : H) (y : Y) (u v : V),
      η (ρ k y) (tangentD ℝ V V (ρ k) y u)
        (tangentD ℝ V V (ρ k) y v) = η y u v)
    (μ : Y → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (equivariant : ∀ (k : H) (y : Y) (ξ : L),
      μ (ρ (k⁻¹) y) (tangentD ℝ L L (fun h : H => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (moment : ∀ (y : Y) (ξ : L) (v : V),
      tangentD ℝ V ℝ (fun z => μ z ξ) y v =
        - (η y (tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 ξ) v)) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    ∃ Ω : P × Y → Form (T × V),
      (∀ (p : P) (y : Y) (u v : T × V),
        Ω (p,y) u v = symplecticCoupling A.form μ η p y u v) ∧
      SmoothClosed Ω ∧
      (∀ (k : H) (p : P) (y : Y) (u v : T × V),
        Ω (π.act (p,k),ρ (k⁻¹) y)
          (tangentD ℝ T T (fun q : P => π.act (q,k)) p u.1,
           tangentD ℝ V V (ρ (k⁻¹)) y u.2)
          (tangentD ℝ T T (fun q : P => π.act (q,k)) p v.1,
           tangentD ℝ V V (ρ (k⁻¹)) y v.2) = Ω (p,y) u v) ∧
      ∀ (p : P) (y : Y) (ξ : L) (v : T × V),
        Ω (p,y) (tangentD ℝ L (T × V)
          (fun k : H => (π.act (p,k),ρ (k⁻¹) y)) 1 ξ) v = 0 := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  let R : Y × H → Y := fun z => ρ (z.2⁻¹) z.1
  have hR : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞ R := actSmooth
  have hR1 : ∀ y : Y, R (y,1) = y := by
    intro y
    change ρ ((1 : H)⁻¹) y = y
    rw [inv_one, actOne]
  have hp : ∀ (k : H) (y : Y) (u v : V),
      η (R (y,k)) (tangentD ℝ V V (fun z : Y => R (z,k)) y u)
        (tangentD ℝ V V (fun z : Y => R (z,k)) y v) = η y u v :=
    fun k y u v => preserves (k⁻¹) y u v
  refine ⟨total A μ η, total_formula A μ η hμ, total_closed A μ η hμ hη, ?_, ?_⟩
  · intro k p y u v
    obtain ⟨f,g,x,hp0,hy0,hf,hg,hdf,hdg⟩ := chartTest (T := T) (V := V) p y
    have h := invariantPlot A μ η R hμ hR equivariant hp hf hg k u v
    rw [hp0, hy0, hdf u, hdg u, hdf v, hdg v] at h
    exact h
  · intro p y ξ v
    obtain ⟨f,g,x,hp0,hy0,hf,hg,hdf,hdg⟩ := chartTest (T := T) (V := V) p y
    have h := horizontalPlot A μ η R hμ hR hR1 equivariant moment hf hg ξ v
    rw [hp0, hy0, hdf v, hdg v] at h
    have hz : tangentD ℝ L (T × V)
        (fun k : H => (π.act (p,k),ρ (k⁻¹) y)) 1 ξ =
        (tangentD ℝ L T (fun k : H => π.act (p,k)) 1 ξ,
         tangentD ℝ L V (fun k : H => R (y,k)) 1 ξ) :=
      pairD (orbitReg π.regularAct p 1) (orbitReg hR y 1) ξ
    rw [hz]
    exact h

end Coupling

end

end NzLean.RelativelyKahlerFibrations.BasicHamiltonianCoupling
