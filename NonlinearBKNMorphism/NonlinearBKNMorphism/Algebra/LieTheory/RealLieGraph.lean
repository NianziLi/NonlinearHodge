import NonlinearBKNMorphism.Algebra.LieTheory.RealLieCoordinates
import Mathlib.Analysis.ODE.ExistUnique

/-!
Li–Sheng, Associated bundles, Definition 2.34. Local integration of the
graph distribution by products of its left-invariant integral curves.
Bracket closure makes the adjoint action of every such curve preserve
the graph. This supplies the tangency assertion for the product chart.
-/

open Filter Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff BigOperators
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Algebra.LieGroups.RealIntegration

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

theorem constantOnBall {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a y : X} {r : ℝ} {f : X → Y}
    (hr : 0 < r) (h : ∀ z ∈ Metric.ball a r, HasFDerivAt f (0 : X →L[ℝ] Y) z)
    (hy : y ∈ Metric.ball a r) : f y = f a := by
  have b := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (C := 0) (fun z hz => (h z hz).differentiableAt)
    (fun z hz => by simp [(h z hz).fderiv]) (Metric.mem_ball_self hr) hy
  rw [zero_mul] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))

private theorem zeroDerivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X} {D : X →L[ℝ] Y}
    (h : HasFDerivAt f D x) (hz : ∀ u, D u = 0) : HasFDerivAt f (0 : X →L[ℝ] Y) x := by
  have e : D = 0 := by
    apply ContinuousLinearMap.ext
    exact hz
  rw [← e]
  exact h

section Graph

variable {P E F G K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group K] [TopologicalSpace K] [ChartedSpace F K]

/-- The left-translated derivative takes values in the graph of a. -/
def Tangent (a : E →L[ℝ] F) (f : P → G) (g : P → K) (x : P) : Prop :=
  ∃ D : P →L[ℝ] E, LeftDeriv E f D x ∧ LeftDeriv F g (a.comp D) x

variable {a : E →L[ℝ] F} {f f' : P → G} {g g' : P → K} {x : P}

theorem Tangent.congr (h : Tangent a f g x) (hf : f' =ᶠ[𝓝 x] f)
    (hg : g' =ᶠ[𝓝 x] g) : Tangent a f' g' x := by
  obtain ⟨D,h1,h2⟩ := h
  exact ⟨D,h1.congr hf,h2.congr hg⟩

theorem Tangent.comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {u : Q → P} {y : Q} {B : Q →L[ℝ] P}
    (h : Tangent a f g (u y)) (hu : HasFDerivAt u B y) :
    Tangent a (fun t => f (u t)) (fun t => g (u t)) y := by
  obtain ⟨D,h1,h2⟩ := h
  exact ⟨D.comp B,h1.comp hu,h2.comp hu⟩

def Preserves (a : E →L[ℝ] F) (u : G) (v : K) : Prop :=
  ∀ w : E, adj F v⁻¹ (a w) = a (adj E u⁻¹ w)

variable [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
  [LieGroup 𝓘(ℝ,F) ∞ K] [IsTopologicalGroup K]

/-- Differentiating the conjugated linear map gives precisely the
bracket defect. Its vanishing is the involutivity calculation. -/
private theorem orbitDerivative
    (ha : ∀ u v, a (tangentBracket ℝ E G u v) = tangentBracket ℝ F K (a u) (a v))
    (h : Tangent a f g x) (v : E) :
    HasFDerivAt (fun y => adj F (g y) (a (adj E (f y)⁻¹ v))) (0 : P →L[ℝ] F) x := by
  obtain ⟨D,hf,hg⟩ := h
  let w := adj E (f x)⁻¹ v
  have du := hf.based.inv.adjoint.clm_apply (hasFDerivAt_const w x)
  have dv := hg.based.adjoint.clm_apply (a.hasFDerivAt.comp x du)
  have dt := (adj F (g x)).hasFDerivAt.comp x dv
  refine (zeroDerivative dt ?_).congr_of_eventuallyEq ?_
  · intro r
    simp [adj_one,ha]
  · exact Eventually.of_forall fun y => by
      change adj F (g y) (a (adj E (f y)⁻¹ v)) =
        adj F (g x) (adj F ((g x)⁻¹ * g y)
          (a (adj E (((f x)⁻¹ * f y)⁻¹) (adj E (f x)⁻¹ v))))
      rw [← adj_mul,← adj_mul,mul_inv_cancel_left,mul_inv_rev,inv_inv,
        mul_assoc,mul_inv_cancel,mul_one]

private theorem preservesNear
    (ha : ∀ u v, a (tangentBracket ℝ E G u v) = tangentBracket ℝ F K (a u) (a v))
    (hf : f x = 1) (hg : g x = 1) (h : ∀ᶠ z in 𝓝 x, Tangent a f g z) :
    ∀ᶠ z in 𝓝 x, Preserves a (f z) (g z) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (show {z | Tangent a f g z} ∈ 𝓝 x from h)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  intro v
  let z := fun t => adj F (g t) (a (adj E (f t)⁻¹ v))
  have eq : z y = z x := constantOnBall (f := z) hr
    (fun t ht => orbitDerivative ha (hs ht) v) hy
  have e : adj F (g y) (a (adj E (f y)⁻¹ v)) = a v := by
    simpa only [z,hf,hg,inv_one,adj_one,ContinuousLinearMap.id_apply] using eq
  have e' := congrArg (adj F (g y)⁻¹) e
  simpa only [← adj_mul,inv_mul_cancel,adj_one,ContinuousLinearMap.id_apply] using e'.symm

private theorem tangentMul (h : Tangent a f g x) (k : Tangent a f' g' x)
    (hs : Preserves a (f' x) (g' x)) :
    Tangent a (fun y => f y * f' y) (fun y => g y * g' y) x := by
  obtain ⟨A,h1,h2⟩ := h
  obtain ⟨B,k1,k2⟩ := k
  refine ⟨_,h1.mul k1,?_⟩
  have e : (adj F (g' x)⁻¹).comp (a.comp A) + a.comp B =
      a.comp ((adj E (f' x)⁻¹).comp A + B) := by
    apply ContinuousLinearMap.ext
    intro v
    change adj F (g' x)⁻¹ (a (A v)) + a (B v) =
      a (adj E (f' x)⁻¹ (A v) + B v)
    rw [hs (A v),map_add]
  rw [← e]
  exact h2.mul k2

end Graph

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smoothSolution [FiniteDimensional ℝ E] {V : E → E} {p : E}
    (hv : ContDiffAt ℝ ∞ V p) :
    ∃ c : ℝ → E, c 0 = p ∧ ContDiffAt ℝ ∞ c 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (V (c t)) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv1 : ContDiffAt ℝ 1 V p := hv.of_le (by decide)
  obtain ⟨c,hc,h⟩ :=
    hv1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  simp_rw [← Real.ball_eq_Ioo, ← Metric.eventually_nhds_iff_ball] at h
  refine ⟨c,hc,?_,h⟩
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    obtain ⟨s,hs,ho,h0⟩ := mem_nhds_iff.mp h
    have hreg : ContDiffOn ℝ 0 c s := contDiffOn_zero.mpr
      (fun t ht => (hs ht).continuousAt.continuousWithinAt)
    exact hreg.contDiffAt (ho.mem_nhds h0)
  | succ n ih =>
    have hV : ContDiffAt ℝ n V (c 0) := by
      rw [hc]
      exact hv.of_le (by simp)
    have hder : ContDiffAt ℝ n (fderiv ℝ c) 0 := by
      let B : E →ₗ[ℝ] (ℝ →L[ℝ] E) :=
        { toFun := fun v => (ContinuousLinearMap.id ℝ ℝ).smulRight v
          map_add' := by
            intro v w
            apply ContinuousLinearMap.ext
            intro t
            exact smul_add t v w
          map_smul' := by
            intro r v
            apply ContinuousLinearMap.ext
            intro t
            exact smul_comm t r v }
      let L : E →L[ℝ] (ℝ →L[ℝ] E) := ⟨B,B.continuous_of_finiteDimensional⟩
      refine (L.contDiff.contDiffAt.comp 0 (hV.comp 0 ih)).congr_of_eventuallyEq ?_
      filter_upwards [h] with t ht
      exact ht.hasFDerivAt.fderiv
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasFDerivAt c (fderiv ℝ c t) t :=
      h.mono fun _ ht => ht.differentiableAt.hasFDerivAt
    simpa only [Nat.cast_succ] using
      (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := n) (f := c) (x := 0)).mpr
        ⟨fderiv ℝ c,hd.exists_mem,hder⟩

/-- A left-invariant integral curve, in a noncentered identity chart. -/
private theorem integralCurve (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G] (v : E) :
    ∃ f : ℝ → G, f 0 = 1 ∧ ContDiffAt ℝ ∞ (fun t => unitChart E G (f t)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), LeftDeriv E f ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t := by
  let e := unitChart E G
  let p := unitCoord E G
  let V := fun z => frame E G z v
  have hv : ContDiffAt ℝ ∞ V p := (frameRegular E G).clm_apply contDiffAt_const
  obtain ⟨c,h0,hc,hd⟩ := smoothSolution hv
  have tc := atLimit hc.continuousAt h0
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ e.target :=
    tc (e.open_target.mem_nhds (unitMem E G))
  refine ⟨fun t => e.symm (c t),?_,?_,?_⟩
  · exact (congrArg e.symm h0).trans (decodeOne E G)
  · refine hc.congr_of_eventuallyEq ?_
    filter_upwards [ht] with t h
    exact e.right_inv h
  · filter_upwards [ht,hd] with t h d
    have d' : HasFDerivAt c ((ContinuousLinearMap.id ℝ ℝ).smulRight (V (c t))) t :=
      d.hasFDerivAt
    have l := leftOfDecode (G := G) d' h
    have eq : (fderiv ℝ (move E ((e.symm (c t))⁻¹)) (c t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (V (c t))) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight v := by
      apply ContinuousLinearMap.ext
      intro r
      change fderiv ℝ (move E ((e.symm (c t))⁻¹)) (c t)
        (r • frame E G (c t) v) = r • v
      rw [map_smul,frameCancel h]
    rw [eq] at l
    exact l

private theorem oneDirection (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : E) (l : P →L[ℝ] ℝ) :
    ∃ f : P → G, f 0 = 1 ∧ ContDiffAt ℝ ∞ (fun t => unitChart E G (f t)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : P), LeftDeriv E f (l.smulRight v) t := by
  obtain ⟨c,h0,hc,hd⟩ := integralCurve E G v
  have hs : ContDiffAt ℝ ∞ (fun t => unitChart E G (c t)) (l 0) := by
    rw [map_zero]
    exact hc
  have tl : Tendsto l (𝓝 0) (𝓝 0) := atLimit l.continuous.continuousAt (map_zero l)
  refine ⟨fun t => c (l t),(congrArg c (map_zero l)).trans h0,
    hs.comp 0 l.contDiff.contDiffAt,?_⟩
  filter_upwards [tl.eventually hd] with t ht
  exact ht.comp l.hasFDerivAt

end Curves

section Patch

variable {E F G K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group K] [TopologicalSpace K] [ChartedSpace F K]

structure Patch (a : E →L[ℝ] F) (D : E →L[ℝ] E) (f : E → G) (g : E → K) : Prop where
  dom : BasedDeriv E f D 0
  cod : BasedDeriv F g (a.comp D) 0
  domSmooth : ContDiffAt ℝ ∞ (fun z => unitChart E G (f z)) 0
  codSmooth : ContDiffAt ℝ ∞ (fun z => unitChart F K (g z)) 0
  tangent : ∀ᶠ z in 𝓝 (0 : E), Tangent a f g z

variable [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
  [IsManifold 𝓘(ℝ,F) ∞ K] [LieGroup 𝓘(ℝ,F) ∞ K] [IsTopologicalGroup K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {a : E →L[ℝ] F}

private theorem patchZero : Patch a 0 (fun _ => (1 : G)) (fun _ => (1 : K)) := by
  have h1 (x : E) : BasedDeriv E (fun _ : E => (1 : G)) 0 x :=
    ⟨continuousAt_const,rfl,hasFDerivAt_const _ _⟩
  have h2 (x : E) : BasedDeriv F (fun _ : E => (1 : K))
      (a.comp (0 : E →L[ℝ] E)) x := by
    rw [ContinuousLinearMap.comp_zero]
    exact ⟨continuousAt_const,rfl,hasFDerivAt_const _ _⟩
  exact ⟨h1 0,h2 0,contDiffAt_const,contDiffAt_const,
    Eventually.of_forall fun x => ⟨0,(h1 x).left,(h2 x).left⟩⟩

private theorem patchMul
    (ha : ∀ u v, a (tangentBracket ℝ E G u v) = tangentBracket ℝ F K (a u) (a v))
    {A B : E →L[ℝ] E} {f f' : E → G} {g g' : E → K}
    (h : Patch a A f g) (k : Patch a B f' g') :
    Patch a (A+B) (fun z => f z * f' z) (fun z => g z * g' z) := by
  have dc := h.cod.mul k.cod
  have eq : a.comp A + a.comp B = a.comp (A+B) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (map_add a (A v) (B v)).symm
  rw [eq] at dc
  refine ⟨h.dom.mul k.dom,dc,h.dom.smoothMul k.dom h.domSmooth k.domSmooth,
    h.cod.smoothMul k.cod h.codSmooth k.codSmooth,?_⟩
  filter_upwards [h.tangent,k.tangent,
    preservesNear ha k.dom.val k.cod.val k.tangent] with z hz kz sz
  exact tangentMul hz kz sz

private theorem patchColumn (a : E →L[ℝ] F) (v : E) (l : E →L[ℝ] ℝ) :
    ∃ f : E → G, ∃ g : E → K, Patch a (l.smulRight v) f g := by
  obtain ⟨f,hf,cf,df⟩ := oneDirection E G v l
  obtain ⟨g,hg,cg,dg⟩ := oneDirection F K (a v) l
  have eq : l.smulRight (a v) = a.comp (l.smulRight v) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (map_smul a (l z) v).symm
  rw [eq] at dg
  refine ⟨f,g,(df.self_of_nhds).at_one hf,(dg.self_of_nhds).at_one hg,cf,cg,?_⟩
  filter_upwards [df,dg] with z hz kz
  exact ⟨_,hz,kz⟩

/-- Successively flowing in a basis of the graph gives an integral
patch whose first projection has identity differential. -/
theorem graphPatch (a : E →L[ℝ] F)
    (ha : ∀ u v, a (tangentBracket ℝ E G u v) = tangentBracket ℝ F K (a u) (a v)) :
    ∃ f : E → G, ∃ g : E → K, Patch a (ContinuousLinearMap.id ℝ E) f g := by
  classical
  let b := Module.finBasis ℝ E
  let l (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    ⟨b.coord i,(b.coord i).continuous_of_finiteDimensional⟩
  let D (i : Fin (Module.finrank ℝ E)) := (l i).smulRight (b i)
  have ex (s : Finset (Fin (Module.finrank ℝ E))) :
      ∃ f : E → G, ∃ g : E → K, Patch a (∑ i ∈ s, D i) f g := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨_,_,patchZero⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨f,g,h⟩ := patchColumn (G := G) (K := K) a (b i) (l i)
      obtain ⟨f',g',k⟩ := ih
      exact ⟨_,_,patchMul ha h k⟩
  have eq : (∑ i, D i) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    change (ContinuousLinearMap.apply ℝ E v) (∑ i, D i) = v
    rw [map_sum]
    change (∑ i, b.repr v i • b i) = v
    exact b.sum_repr v
  rw [← eq]
  exact ex Finset.univ

end Patch

end

end ComplexFiberBundle.Algebra.LieGroups.RealIntegration
