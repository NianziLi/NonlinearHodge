import NonlinearBKNMorphism.Geometry.Mabuchi.SpatialJets
import Mathlib.Analysis.Complex.Liouville

noncomputable section

open Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitLimits

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

/- The holomorphic convergence step in the proof of Lemma 5.26,
Harmonic maps to (H₀,g_{L²}). We use Cauchy's inequality on complex
lines. This formulation also works for a filter of maps, with no
countability hypothesis on the parameter space. -/

theorem rectangle {A B : Type*} {l : Filter A} {k : Filter B}
    {s : Set A} {t : Set B} (hs : s ∈ l) (ht : t ∈ k) :
    s ×ˢ t ∈ l ×ˢ k :=
  Filter.mem_prod_iff.mpr ⟨s,hs,t,ht,Set.Subset.rfl⟩

theorem tube {A X : Type*} [TopologicalSpace X] {l : Filter A}
    {K : Set X} (hK : IsCompact K) (P : A → X → Prop)
    (h : ∀ x ∈ K, ∀ᶠ t in l ×ˢ 𝓝 x, P t.1 t.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  classical
  have localTube (x : ↥K) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ᶠ i in l, ∀ y ∈ U, P i y := by
    obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp (h x.val x.property)
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ht
    refine ⟨U,ho,hx,?_⟩
    filter_upwards [hs] with i hi y hy
    exact hst (show (i,y) ∈ s ×ˢ t from ⟨hi,hU hy⟩)
  choose U ho hx hp using localTube
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
  have hf (a : Finset ↥K) : ∀ᶠ i in l, ∀ x ∈ a, ∀ y ∈ U x, P i y := by
    induction a using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert x a _ ih =>
      filter_upwards [hp x,ih] with i hxi hai b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hxi
      · exact hai b hb
  filter_upwards [hf s] with i hi y hy
  obtain ⟨b,hb,hu⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact hi b hb y hu

theorem freeze {A X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {l : Filter A} {f : A → X → Z} {x : X} {z : Z}
    (h : Tendsto (fun p : A × X => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 z)) :
    Tendsto (fun i => f i x) l (𝓝 z) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

section Calculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]

theorem opBound (D : E →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : E, ‖v‖ = 1 → ‖D v‖ ≤ M) : ‖D‖ ≤ M := by
  apply D.opNorm_le_bound hM
  intro v
  by_cases hv : v = 0
  · simp only [hv,map_zero,norm_zero,mul_zero,le_refl]
  have hn := norm_pos_iff.mpr hv
  have he : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hb := h _ he
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    ← div_eq_inv_mul,div_le_iff₀ hn] at hb
  exact hb

private theorem cauchyBound (f g : E → F) (x y : E) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ∀ z ∈ closedBall (0 : E) R, DifferentiableAt ℂ f (x+z))
    (hg : ∀ z ∈ closedBall (0 : E) R, DifferentiableAt ℂ g (y+z))
    (hb : ∀ z ∈ closedBall (0 : E) R, ‖f (x+z) - g (y+z)‖ ≤ C) :
    ‖fderiv ℝ f x - fderiv ℝ g y‖ ≤ C/R := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  apply opBound _ (div_nonneg hC hR.le)
  intro v hv
  let a (z : E) (t : ℂ) := z + t • v
  have ha (z : E) (t : ℂ) : HasDerivAt (a z) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have hm (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) R) :
      t • v ∈ closedBall (0 : E) R := by
    rw [mem_closedBall,dist_zero_right,norm_smul,hv,mul_one]
    simpa only [mem_closedBall,dist_zero_right] using ht
  let b : ℂ → F := fun t => f (a x t) - g (a y t)
  have hd : DifferentiableOn ℂ b (closedBall 0 R) := by
    intro t ht
    exact (((hf _ (hm t ht)).comp t (ha x t).differentiableAt).sub
      ((hg _ (hm t ht)).comp t (ha y t).differentiableAt)).differentiableWithinAt
  have he (u : E → F) (z : E) (hu : DifferentiableAt ℂ u z) :
      HasDerivAt (fun t => u (a z t)) (fderiv ℝ u z v) 0 := by
    have hz : DifferentiableAt ℂ u (a z 0) := by
      simpa only [a,zero_smul,add_zero] using hu
    rw [(hu.hasFDerivAt.restrictScalars ℝ).fderiv]
    change HasDerivAt (fun t => u (a z t)) (fderiv ℂ u z v) 0
    have h := hz.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (ha z 0)
    simpa only [Function.comp_def,a,zero_smul,add_zero] using h
  have hfx : DifferentiableAt ℂ f x := by
    simpa only [add_zero] using hf 0 (mem_closedBall_self hR.le)
  have hgy : DifferentiableAt ℂ g y := by
    simpa only [add_zero] using hg 0 (mem_closedBall_self hR.le)
  have h0 : HasDerivAt b (fderiv ℝ f x v - fderiv ℝ g y v) 0 :=
    (he f x hfx).sub (he g y hgy)
  have hbb : ∀ t ∈ sphere (0 : ℂ) R, ‖b t‖ ≤ C := by
    intro t ht
    exact hb _ (hm t (sphere_subset_closedBall ht))
  have hdc : DiffContOnCl ℂ b (ball (0 : ℂ) R) :=
    ⟨hd.mono ball_subset_closedBall,
      hd.continuousOn.mono (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc hbb
  rw [h0.deriv] at h
  exact h

private theorem remainder (f : E → F) (A : E →L[ℝ] F)
    {x y z : E} {r C : ℝ}
    (h : ∀ u ∈ ball x r, DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u - A‖ ≤ C)
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    ‖f z - f y - A (z-y)‖ ≤ C * ‖z-y‖ := by
  let k : E → F := fun u => f u - A u
  have hd (u : E) (hu : u ∈ ball x r) : DifferentiableAt ℝ k u :=
    (h u hu).1.sub A.differentiableAt
  have hb (u : E) (hu : u ∈ ball x r) : ‖fderiv ℝ k u‖ ≤ C := by
    have he : HasFDerivAt k (fderiv ℝ f u - A) u :=
      (h u hu).1.hasFDerivAt.sub A.hasFDerivAt
    rw [he.fderiv]
    exact (h u hu).2
  have hm := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hd hb hy hz
  have he : k z - k y = f z - f y - A (z-y) := by
    dsimp only [k]
    rw [map_sub]
    abel
  rwa [he] at hm

private theorem limitOfPairs {α β : Type*} [MetricSpace β] [CompleteSpace β]
    {l : Filter α} [l.NeBot] (D : α → β)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l, dist (D p.1) (D p.2) < ε) :
    ∃ a : β, Tendsto D l (𝓝 a) := by
  have hc : Cauchy (map D l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨u,hu,v,hv,huv⟩ := Filter.mem_prod_iff.mp (h ε hε)
    refine ⟨D '' (u ∩ v),?_,?_⟩
    · change D ⁻¹' (D '' (u ∩ v)) ∈ l
      exact mem_of_superset (inter_mem hu hv) (fun p hp => ⟨p,hp,rfl⟩)
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      have hpq : (p,q) ∈ u ×ˢ v := ⟨hp.1,hq.2⟩
      have hd : dist (D p) (D q) < ε := huv hpq
      exact hd
  obtain ⟨a,ha⟩ := CompleteSpace.complete hc
  exact ⟨a,ha⟩

/-- Cauchy's estimate on a common coordinate ball makes the spatial
real derivatives a Cauchy family in the operator norm. -/
private theorem spatialDerivativeLimit {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → E → F) (g : E → F) (x : E)
    (hl : ∀ᶠ y in 𝓝 x, Tendsto (fun p : ι × E => f p.1 p.2)
      (l ×ˢ 𝓝 y) (𝓝 (g y)))
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (f p.1) p.2) :
    ∃ A : E →L[ℝ] F, Tendsto (fun p : ι × E => fderiv ℝ (f p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 A) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let L := l ×ˢ 𝓝 x
  let D (p : ι × E) := fderiv ℝ (f p.1) p.2
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hd
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hl)
  let R := r/2
  have hR : 0 < R := half_pos hr
  have he : ∀ᶠ p in L, ∀ z ∈ closedBall (0 : E) R,
      DifferentiableAt ℂ (f p.1) (p.2+z) := by
    filter_upwards [rectangle hs (ball_mem_nhds x hR)] with p hp z hz
    have h1 := mem_ball.mp hp.2
    have h2 := mem_closedBall.mp hz
    rw [dist_zero_right] at h2
    have hx : p.2+z ∈ ball x r := by
      rw [mem_ball]
      have hh := dist_triangle (p.2+z) p.2 x
      rw [dist_eq_norm (p.2+z) p.2,add_sub_cancel_left] at hh
      dsimp only [R] at h1 h2
      linarith
    exact hst (show (p.1,p.2+z) ∈ s ×ˢ t from ⟨hp.1,(hr' hx).1⟩)
  have hpair : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in L ×ˢ L,
      dist (D p.1) (D p.2) < ε := by
    intro ε hε
    let C := ε/2 * R
    have hC : 0 < C := mul_pos (half_pos hε) hR
    have hb : ∀ᶠ p in L ×ˢ L, ∀ z ∈ closedBall (0 : E) R,
        ‖f p.1.1 (p.1.2+z) - f p.2.1 (p.2.2+z)‖ ≤ C := by
      apply tube (isCompact_closedBall (0 : E) R)
      intro z hz
      have hzx : x+z ∈ ball x r := by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
        have hh := mem_closedBall.mp hz
        rw [dist_zero_right] at hh
        dsimp only [R] at hh
        linarith
      have hlim : Tendsto (fun p : ι × E => f p.1 p.2)
          (l ×ˢ 𝓝 (x+z)) (𝓝 (g (x+z))) := (hr' hzx).2
      let J := (L ×ˢ L) ×ˢ 𝓝 z
      have hp : Tendsto (fun a : ((ι × E) × (ι × E)) × E => a.1.1) J L :=
        tendsto_fst.comp tendsto_fst
      have hq : Tendsto (fun a : ((ι × E) × (ι × E)) × E => a.1.2) J L :=
        tendsto_snd.comp tendsto_fst
      have hp' := hlim.comp ((tendsto_fst.comp hp).prodMk
        ((tendsto_snd.comp hp).add tendsto_snd))
      have hq' := hlim.comp ((tendsto_fst.comp hq).prodMk
        ((tendsto_snd.comp hq).add tendsto_snd))
      have hne : ‖g (x+z)-g (x+z)‖ < C := by
        rw [sub_self,norm_zero]
        exact hC
      exact ((hp'.sub hq').norm.eventually (isOpen_Iio.mem_nhds hne)).mono
        (fun _ h => le_of_lt h)
    have hclose : ∀ᶠ p in L ×ˢ L, dist (D p.1) (D p.2) < ε := by
      filter_upwards [hb,rectangle he he] with p hp hpe
      rw [dist_eq_norm]
      have h := cauchyBound (f p.1.1) (f p.2.1) p.1.2 p.2.2
        hR hC.le hpe.1 hpe.2 hp
      refine h.trans_lt ?_
      dsimp only [C]
      rw [mul_div_cancel_right₀ _ hR.ne']
      linarith
    exact hclose
  exact limitOfPairs (l := L) D hpair

/-- A locally jointly convergent family of holomorphic functions has a
holomorphic limit. Its first real derivatives converge jointly as well. -/
theorem jointLimit {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → E → F) (g : E → F) (x : E)
    (hl : ∀ᶠ y in 𝓝 x, Tendsto (fun p : ι × E => f p.1 p.2)
      (l ×ˢ 𝓝 y) (𝓝 (g y)))
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableAt ℂ (f p.1) p.2) :
    DifferentiableAt ℂ g x ∧
    Tendsto (fun p : ι × E => fderiv ℝ (f p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x)) := by
  let L := l ×ˢ 𝓝 x
  let D (p : ι × E) := fderiv ℝ (f p.1) p.2
  obtain ⟨A,hA'⟩ := spatialDerivativeLimit l f g x hl hd
  have hA : Tendsto D L (𝓝 A) := hA'
  have hreal : HasFDerivAt g A x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr ?_
    intro ε hε
    have hn := (Metric.tendsto_nhds.mp hA ε hε).and hd
    obtain ⟨a,ha,b,hb,hab⟩ := Filter.mem_prod_iff.mp hn
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (inter_mem hb hl)
    have hx : x ∈ ball x δ := mem_ball_self hδ
    have hu : ∀ᶠ u in 𝓝 (0 : E), x+u ∈ ball x δ := by
      have hh : Tendsto (fun u : E => x+u) (𝓝 0) (𝓝 x) := by
        have hi : Tendsto (fun u : E => u) (𝓝 0) (𝓝 0) := tendsto_id
        simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hi
      exact hh (ball_mem_nhds _ hδ)
    filter_upwards [hu] with u hux
    have hf : Tendsto (fun i => f i (x+u)) l (𝓝 (g (x+u))) :=
      freeze (f := f) (x := x+u) (hδ' hux).2
    have hg : Tendsto (fun i => f i x) l (𝓝 (g x)) :=
      freeze (f := f) (x := x) (hδ' hx).2
    refine le_of_tendsto ((hf.sub hg).sub (tendsto_const_nhds (x := A u))).norm ?_
    filter_upwards [ha] with i hi
    have hder (z : E) (hz : z ∈ ball x δ) :
        DifferentiableAt ℝ (f i) z ∧ ‖fderiv ℝ (f i) z - A‖ ≤ ε := by
      have hh := hab (show (i,z) ∈ a ×ˢ b from ⟨hi,(hδ' hz).1⟩)
      refine ⟨hh.2.restrictScalars ℝ,?_⟩
      have hh' : dist (fderiv ℝ (f i) z) A < ε := hh.1
      rw [dist_eq_norm] at hh'
      exact hh'.le
    have hh := remainder (f i) A hder hx hux
    rw [add_sub_cancel_left] at hh
    exact hh
  have hlin (c : ℂ) (v : E) : A (c • v) = c • A v := by
    have heq : ∀ᶠ p in L, D p (c • v) = c • D p v := by
      filter_upwards [hd] with p hp
      dsimp only [D]
      rw [(hp.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact map_smul (fderiv ℂ (f p.1) p.2) c v
    have evalAt (u : E) : Tendsto (fun p => D p u) L (𝓝 (A u)) := by
      have hc : Continuous (fun T : E →L[ℝ] F => T u) := by fun_prop
      exact (hc.tendsto A).comp hA
    have h1 := evalAt (c • v)
    have h2 := (tendsto_const_nhds (x := c)).smul (evalAt v)
    exact tendsto_nhds_unique (h1.congr' heq) h2
  let B : E →L[ℂ] F :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := hlin
      cont := A.continuous }
  have hc' : HasFDerivAt g B x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hreal ⊢
    exact hreal
  refine ⟨hc'.differentiableAt,?_⟩
  rw [hreal.fderiv]
  exact hA

private theorem derivativeContinuous {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContinuousAt (fderiv ℝ f) x := by
  have H := jointLimit (𝓝 x) (fun _ : E => f) f x
    (h.mono fun _ hy => hy.continuousAt.tendsto.comp tendsto_snd)
    (tendsto_snd.eventually h)
  have hp : Tendsto (fun y : E => (x,y)) (𝓝 x) (𝓝 x ×ˢ 𝓝 x) :=
    (tendsto_const_nhds (x := x)).prodMk tendsto_id
  have hd : Tendsto (fun p : E × E => fderiv ℝ f p.2)
      (𝓝 x ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x)) := H.2
  have ht := hd.comp hp
  exact ht

private theorem secantLimit {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : E) :
    Tendsto (fun p : ℝ × E => p.1⁻¹ • (f (p.2 + p.1 • v) - f p.2))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x v)) := by
  by_cases hv : v = 0
  · subst v
    simp only [smul_zero,add_zero,sub_self,map_zero]
    exact tendsto_const_nhds
  have hp := norm_pos_iff.mpr hv
  let L := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 x
  have ht : Tendsto (fun p : ℝ × E => p.1) L (𝓝[≠] 0) := tendsto_fst
  have hy : Tendsto (fun p : ℝ × E => p.2) L (𝓝 x) := tendsto_snd
  have hz : Tendsto (fun p : ℝ × E => p.2 + p.1 • v) L (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      hy.add ((ht.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := v)))
  have hn : ∀ᶠ p in L, p.1 ≠ 0 := ht.eventually self_mem_nhdsWithin
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let C := ε/2/‖v‖
  have hC : 0 < C := div_pos (half_pos hε) hp
  have hc := Metric.tendsto_nhds.mp (derivativeContinuous h).tendsto C hC
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem h hc)
  have hb (z : E) (hz' : z ∈ ball x r) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C := by
    have hh := hr' hz'
    refine ⟨hh.1.restrictScalars ℝ,?_⟩
    have hdist : dist (fderiv ℝ f z) (fderiv ℝ f x) < C := hh.2
    rw [dist_eq_norm] at hdist
    exact hdist.le
  filter_upwards [hn,hy.eventually (ball_mem_nhds _ hr),
    hz.eventually (ball_mem_nhds _ hr)] with p hn' hy' hz'
  have H := remainder f (fderiv ℝ f x) hb hy' hz'
  rw [add_sub_cancel_left,map_smul,norm_smul] at H
  have he : p.1⁻¹ • (f (p.2+p.1 • v) - f p.2) - fderiv ℝ f x v =
      p.1⁻¹ • (f (p.2+p.1 • v) - f p.2 - p.1 • fderiv ℝ f x v) := by
    symm
    rw [smul_sub,inv_smul_smul₀ hn']
  rw [dist_eq_norm,he,norm_smul,norm_inv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left H (by positivity)) ?_
  have hn'' := norm_ne_zero_iff.mpr hn'
  have he' : ‖p.1‖⁻¹ * (C * (‖p.1‖ * ‖v‖)) = ε/2 := by
    dsimp only [C]
    field_simp
  rw [he']
  linarith

private theorem directionHolomorphic {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℝ f y v) x := by
  let q (t : ℝ) (y : E) := t⁻¹ • (f (y+t • v) - f y)
  let L := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 x
  have ht : Tendsto (fun p : ℝ × E => p.1) L (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hy : Tendsto (fun p : ℝ × E => p.2) L (𝓝 x) := tendsto_snd
  have hz : Tendsto (fun p : ℝ × E => p.2+p.1 • v) L (𝓝 x) := by
    simpa only [zero_smul,add_zero] using hy.add (ht.smul (tendsto_const_nhds (x := v)))
  have hd : ∀ᶠ p in L, DifferentiableAt ℂ (q p.1) p.2 := by
    filter_upwards [hy.eventually h,hz.eventually h] with p h1 h2
    have ht' : DifferentiableAt ℂ (fun z : E => z+p.1 • v) p.2 :=
      differentiableAt_id.add_const _
    exact ((h2.comp p.2 ht').sub h1).const_smul _
  exact (jointLimit (𝓝[≠] (0 : ℝ)) q (fun y => fderiv ℝ f y v) x
    ((eventually_eventually_nhds.mpr h).mono fun _ hy' => secantLimit hy' v) hd).1

private theorem derivativeHolomorphic {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    DifferentiableAt ℂ (fderiv ℝ f) x := by
  let b := Module.finBasis ℝ E
  let e (i : Fin (Module.finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let mR (i : Fin (Module.finrank ℝ E)) : F →ₗ[ℝ] (E →L[ℝ] F) :=
    { toFun := fun v => (e i).smulRight v
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro z
        exact smul_add (e i z) u v
      map_smul' := by
        intro c v
        apply ContinuousLinearMap.ext
        intro z
        exact smul_comm (e i z) c v }
  let m (i : Fin (Module.finrank ℝ E)) : F →L[ℂ] (E →L[ℝ] F) :=
    { toFun := mR i
      map_add' := (mR i).map_add
      map_smul' := by
        intro c v
        apply ContinuousLinearMap.ext
        intro z
        exact smul_comm (e i z) c v
      cont := (mR i).toContinuousLinearMap.continuous }
  have he : (fun y => ∑ i, m i (fderiv ℝ f y (b i))) = fderiv ℝ f := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.sum_apply]
    change (∑ i, b.repr z i • fderiv ℝ f y (b i)) = fderiv ℝ f y z
    simpa only [map_sum,map_smul] using congrArg (fderiv ℝ f y) (b.sum_repr z)
  have aux (s : Finset (Fin (Module.finrank ℝ E))) :
      DifferentiableAt ℂ (fun y => ∑ i ∈ s, m i (fderiv ℝ f y (b i))) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact differentiableAt_const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((m i).differentiableAt.comp x (directionHolomorphic h (b i))).add ih
  rw [← he]
  exact aux Finset.univ

/-- Joint continuity of a locally holomorphic family gives joint
continuity of every spatial jet, including derivatives in real coordinates. -/
theorem holomorphicJets {P : Type} [TopologicalSpace P] (k : ℕ)
    (f : P → E → F) (q : P × E)
    (h : ∀ᶠ t in 𝓝 q, ContinuousAt (fun u : P × E => f u.1 u.2) t ∧
      DifferentiableAt ℂ (f t.1) t.2) : SpatialJets k f q := by
  induction k generalizing F with
  | zero => exact (mem_of_mem_nhds h).1
  | succ k ih =>
    refine ⟨(mem_of_mem_nhds h).1,h.mono (fun _ ht => ht.2.restrictScalars ℝ),?_⟩
    apply ih
    filter_upwards [eventually_eventually_nhds.mpr h] with t ht
    rcases t with ⟨p,x⟩
    have hs := SpatialJets.alongSlice ht
    constructor
    · have hl : ∀ᶠ y in 𝓝 x, Tendsto (fun t : P × E => f t.1 t.2)
          (𝓝 p ×ˢ 𝓝 y) (𝓝 (f p y)) := by
        filter_upwards [hs] with y hy
        rw [← nhds_prod_eq]
        exact hy.1
      have hd : ∀ᶠ t in 𝓝 p ×ˢ 𝓝 x, DifferentiableAt ℂ (f t.1) t.2 := by
        rw [← nhds_prod_eq]
        exact ht.mono fun _ hu => hu.2
      have hh := (jointLimit (𝓝 p) f (f p) x hl hd).2
      rw [← nhds_prod_eq] at hh
      exact hh
    · exact derivativeHolomorphic (hs.mono fun _ hu => hu.2)

end Calculus

end ComplexFiberBundle.Geometry.Mabuchi.OrbitLimits

end