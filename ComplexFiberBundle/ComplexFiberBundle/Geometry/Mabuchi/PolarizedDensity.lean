import ComplexFiberBundle.Geometry.Mabuchi.OrbitStationarity

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn RealBil)
open Equivariant
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}

/-- A local spacetime expression for an energy on the source. -/
private def HasChartFormula (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ → S → ℝ) : Prop :=
  ∀ s : S, ∃ (c : S → X) (L : ℝ → X → ℝ),
    (∀ᶠ p in 𝓝 ((0 : ℝ),s), ContinuousAt c p.2 ∧
      ContDiffAt ℝ ∞ (Function.uncurry L) (p.1,c p.2)) ∧
    (∀ᶠ p in 𝓝 ((0 : ℝ),s), r p.1 p.2 = L p.1 (c p.2))

omit [MeasurableSpace S] in
private lemma regularFromCharts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ → S → ℝ} (h : HasChartFormula X r) : Families.Regular r := by
  intro s
  obtain ⟨c,L,hn,he⟩ := h s
  let κ := fun p : ℝ × S => (p.1,c p.2)
  have hκ (p : ℝ × S) (hc : ContinuousAt c p.2) : ContinuousAt κ p :=
    continuousAt_fst.prodMk (hc.comp continuousAt_snd)
  have hed : ∀ᶠ p in 𝓝 ((0 : ℝ),s),
      fderiv ℝ (fun t => r t p.2) p.1 = fderiv ℝ (fun t => L t (c p.2)) p.1 := by
    filter_upwards [nearby he] with p he'
    have ht' : ContinuousAt (fun t => (t,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
    have hline : (fun t => r t p.2) =ᶠ[𝓝 p.1] fun t => L t (c p.2) :=
      ht'.tendsto.eventually he'
    exact hline.fderiv_eq
  filter_upwards [hn,nearby he,nearby hed] with p hp' he' hed'
  have hL : ContDiffAt ℝ ∞ (Function.uncurry L) (p.1,c p.2) := hp'.2
  have hlin : (fun t => r t p.2) =ᶠ[𝓝 p.1] fun t => L t (c p.2) :=
    (show ContinuousAt (fun t => (t,p.2)) p.1 from
      continuousAt_id.prodMk continuousAt_const).tendsto.eventually he'
  have h₁ : ContDiffAt ℝ ∞ (fun t => L t (c p.2)) p.1 := by
    have hι : ContDiffAt ℝ ∞ (fun t : ℝ => (t, c p.2)) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcomp := hL.comp p.1 hι
    exact hcomp
  have ev : Function.uncurry r =ᶠ[𝓝 p] (Function.uncurry L ∘ κ) := he'
  have ed : (fun w : ℝ × S => fderiv ℝ (fun t => r t w.2) w.1) =ᶠ[𝓝 p]
      (fun w : ℝ × S => fderiv ℝ (fun t => L t (c w.2)) w.1) := hed'
  have hc₁ : ContinuousAt (Function.uncurry L ∘ κ) p :=
    hL.continuousAt.tendsto.comp (hκ p hp'.1).tendsto
  have hc₂ : ContinuousAt
      (fun w : ℝ × S => fderiv ℝ (fun t => L t (c w.2)) w.1) p :=
    (Potential.leftDerivative hL).continuousAt.tendsto.comp (hκ p hp'.1).tendsto
  exact ⟨hc₁.congr ev.symm,
    (h₁.congr_of_eventuallyEq hlin).differentiableAt (by simp),
    hc₂.congr ed.symm⟩

/-- Polarize the diagonal energy in a fixed chart, then use the
coordinate-change identity for the inverse metric.  The input pairing
does not need to be presented as symmetric. -/
private lemma polar_trace (B : MetricAtlas d μ) (i s : S) (hs : s ∈ (B.c i).source)
    (E : ℝ → Rn d → ℝ) (t : ℝ)
    (P : (ℝ × Rn d) →ₗ[ℝ] (ℝ × Rn d) →ₗ[ℝ] ℝ)
    (he : ∀ v, E t v = P (0,fderiv ℝ (B.tr s i) (B.c s s) v)
      (0,fderiv ℝ (B.tr s i) (B.c s s) v)) :
    energyTerm B s E t = (2:ℝ)⁻¹ * ∑ a, ∑ b, B.g i (B.c i s) a b *
      (P (0,axis a) (0,axis b) + P (0,axis b) (0,axis a)) := by
  let ι := LinearMap.inr ℝ ℝ (Rn d)
  let H := (P + P.flip).compl₁₂ ι ι
  let K : RealBil (Rn d) := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp H)
  let L := fderiv ℝ (B.tr s i) (B.c s s)
  have hK (u v : Rn d) : K u v = P (0,u) (0,v) + P (0,v) (0,u) := rfl
  have hdiag (v : Rn d) : E t v = P (ι (L v)) (ι (L v)) := he v
  have hpol (u v : Rn d) : E t (u+v) - E t u - E t v = K (L u) (L v) := by
    simp only [hdiag, map_add, LinearMap.add_apply]
    change _ = P (ι (L u)) (ι (L v)) + P (ι (L v)) (ι (L u))
    ring
  calc
    _ = (2:ℝ)⁻¹ * ∑ a, ∑ b, B.g s (B.c s s) a b * K (L (axis a)) (L (axis b)) := by
      unfold energyTerm
      simp only [Finset.mul_sum, hpol]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change B.g s (B.c s s) a b / 2 * K (L (axis a)) (L (axis b)) = _
      ring
    _ = (2:ℝ)⁻¹ * ∑ a, ∑ b, B.g i (B.c i s) a b * K (axis a) (axis b) :=
      congrArg (fun x : ℝ => (2:ℝ)⁻¹ * x) (B.traceChange s i s (B.center s) hs K)
    _ = _ := by simp only [hK]

/-- Smoothness of the pullback pairings in spacetime charts and
invariance along spatial tangent vectors imply the regularity needed
for differentiation under the source integral. -/
theorem energy_regular (B : MetricAtlas d μ) (e : S → ℝ → Rn d → ℝ)
    (P : S → (ℝ × Rn d) → (ℝ × Rn d) →ₗ[ℝ] (ℝ × Rn d) →ₗ[ℝ] ℝ)
    (hp : ∀ i : S, ∀ᶠ p in 𝓝 ((0 : ℝ),B.c i i), ∀ v w,
      ContDiffAt ℝ ∞ (fun u => P i u v w) p)
    (he : ∀ i : S, ∀ᶠ p in 𝓝 ((0 : ℝ),i), ∀ v, e p.2 p.1 v =
      P i (p.1,B.c i p.2) (0, fderiv ℝ (B.tr p.2 i) (B.c p.2 p.2) v)
        (0, fderiv ℝ (B.tr p.2 i) (B.c p.2 p.2) v)) :
    Families.Regular (fun t i => energyTerm B i (e i) t) := by
  apply regularFromCharts (X := Rn d)
  intro i
  let c := B.c i
  let L := fun (t : ℝ) (z : Rn d) => (2:ℝ)⁻¹ * ∑ a, ∑ b, B.g i z a b *
    (P i (t,z) (0,axis a) (0,axis b) + P i (t,z) (0,axis b) (0,axis a))
  have hc : i ∈ c.source := B.center i
  have hs : ∀ᶠ p in 𝓝 ((0 : ℝ),i), p.2 ∈ c.source :=
    (continuous_snd.tendsto ((0 : ℝ),i)) (c.open_source.mem_nhds hc)
  have ht : Tendsto (fun p : ℝ × S => (p.1,c p.2)) (𝓝 ((0:ℝ),i)) (𝓝 ((0:ℝ),c i)) :=
    (continuousAt_fst.prodMk ((c.continuousAt hc).comp continuousAt_snd)).tendsto
  refine ⟨c,L,?_,?_⟩
  · filter_upwards [hs, ht.eventually (hp i)] with p hsrc hsm
    refine ⟨c.continuousAt hsrc,?_⟩
    let u (a b : Fin d) (w : ℝ × Rn d) := B.g i w.2 a b *
      (P i w (0,axis a) (0,axis b) + P i w (0,axis b) (0,axis a))
    have hπ : ContDiffAt ℝ ∞ (fun w : ℝ × Rn d => w.2) (p.1,c p.2) := contDiffAt_snd
    have hg (a b : Fin d) : ContDiffAt ℝ ∞ (fun z => B.g i z a b) (c p.2) :=
      B.smooth i _ (c.map_source hsrc) a b
    have hc' (a b : Fin d) : ContDiffAt ℝ ∞ (fun w : ℝ × Rn d => B.g i w.2 a b)
        (p.1,c p.2) := by
      exact ContDiffAt.comp (g := fun z => B.g i z a b) (p.1,c p.2) (hg a b) hπ
    have hu (a b : Fin d) : ContDiffAt ℝ ∞ (u a b) (p.1,c p.2) :=
      (hc' a b).mul
        ((hsm (0,axis a) (0,axis b)).add (hsm (0,axis b) (0,axis a)))
    have hrow (a : Fin d) : ContDiffAt ℝ ∞ (fun w => ∑ b, u a b w) (p.1,c p.2) :=
      Potential.smoothSum Finset.univ (u a) (fun b _ => hu a b)
    have hsum : ContDiffAt ℝ ∞ (fun w => ∑ a, ∑ b, u a b w) (p.1,c p.2) :=
      Potential.smoothSum Finset.univ (fun a w => ∑ b, u a b w) (fun a _ => hrow a)
    exact (show ContDiffAt ℝ ∞ (fun _ : ℝ × Rn d => (2:ℝ)⁻¹) (p.1,c p.2) from
      contDiffAt_const).mul hsum
  · filter_upwards [hs, he i] with p hsrc hp'
    exact polar_trace B i p.2 hsrc (e p.2) p.1 (P i (p.1,c p.2)) hp'

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {C : SheetCover B Γ U}
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y}

lemma ray_basePoint_lift (C : SheetCover B Γ U) (i : S) (v : Rn d) (s : ℝ) :
    ray C (basePoint C i) v s = C.lift i (B.c i i + s • v) := by
  have turn : C.turn (basePoint C i) = 1 := by
    apply (C.sheets i (basePoint C i) (by rw [basePoint_proj]; exact B.center i)).unique
    · have h := C.turn_spec (basePoint C i)
      rw [basePoint_proj] at h ⊢
      exact h
    · rw [one_smul,basePoint_proj]
      rfl
  rw [ray,turn,one_smul,basePoint_proj]

/-- Restrict a spacetime chart and its normalized differential to a source
line and the independent variation parameter. The common open rectangle
is chosen separately for each spatial direction. -/
theorem make_evaluations {H : ℝ → U → Forms n Y} {i : S} {W : Set (ℝ × Rn d)}
    {J : Rn d → Rn d →L[ℝ] ℝ} {D : (ℝ × Rn d) → (ℝ × Rn d) →ₗ[ℝ] (Y → ℝ)}
    {F : ℝ × Rn d → Forms n Y} (hF : F = fun p => H p.1 (C.lift i p.2))
    (ho : IsOpen W) (hi : ((0:ℝ),B.c i i) ∈ W) (hk : ∀ x ∈ W, PotentialClass Ω (F x))
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : (ℝ × Rn d) × Coord n => F u.1 c u.2) (W ×ˢ c.dom))
    (hn : ∀ x ∈ W, ∀ v, NormalAt (F x) (D x v))
    (hd : ∀ v, ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : (ℝ × Rn d) × Coord n => D u.1 v (c.param u.2)) (W ×ˢ c.dom))
    (hr : ∀ x ∈ W, ∀ v, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      fderiv ℝ (fun y => F y c z a b) x v = 2 * ddc (D x v) c z a b)
    (hj : ∀ z, ((0:ℝ),z) ∈ W → ∀ v : Rn d, J z v =
      potentialMetric (F (0,z)) (D (0,z) (0,v)) (D (0,z) (1,0))) :
    Evaluations Ω C H i (spatialSquare C H i) J (D (0,B.c i i) (1,0)) := by
  have scalar (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
      ContDiffOn ℝ ∞ (fun y => F y c z a b) W := by
    have h : ContDiffOn ℝ ∞ (fun y : ℝ × Rn d => (y,z)) W :=
      contDiffOn_id.prodMk contDiffOn_const
    exact (((hf c).comp h (fun _ hy => ⟨hy,hz⟩)).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  have curve (I : Set ℝ) (r : ℝ → ℝ × Rn d) (w : ℝ × Rn d)
      (hmem : ∀ s ∈ I, r s ∈ W) (hs : ContDiff ℝ ∞ r)
      (hder : ∀ s : ℝ, HasDerivAt r w s) :
      ClassGeometry.FormCurve Ω I (fun s => F (r s)) (fun s => D (r s) w) := by
    refine ⟨fun s h => hk _ (hmem s h),?_,fun s h => hn _ (hmem s h) w,?_⟩
    · intro c
      have h : ContDiff ℝ ∞ (fun p : ℝ × Coord n => (r p.1,p.2)) :=
        (hs.comp contDiff_fst).prodMk contDiff_snd
      exact (hf c).comp h.contDiffOn (fun _ h' => ⟨hmem _ h'.1,h'.2⟩)
    · intro s h c z hz a b
      rw [← hr _ (hmem s h) w c z hz a b]
      have hdiff := (scalar c z hz a b).contDiffAt (ho.mem_nhds (hmem s h))
      exact (hdiff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hder s)
  have smooth (I : Set ℝ) (r : ℝ → ℝ × Rn d) (w : ℝ × Rn d)
      (hmem : ∀ s ∈ I, r s ∈ W) (hs : ContDiff ℝ ∞ r) :
      SmoothAlong (n := n) I (fun s => D (r s) w) := by
    intro c
    have h : ContDiff ℝ ∞ (fun p : ℝ × Coord n => (r p.1,p.2)) :=
      (hs.comp contDiff_fst).prodMk contDiff_snd
    exact (hd w c).comp h.contDiffOn (fun _ h' => ⟨hmem _ h'.1,h'.2⟩)
  intro v
  let l : ℝ → Rn d := fun s => B.c i i + s • v
  let x : ℝ → ℝ → ℝ × Rn d := fun s t => (t,l s)
  have e (s t : ℝ) : H t (ray C (basePoint C i) v s) = F (x s t) := by
    rw [ray_basePoint_lift,hF]
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hx : ContDiff ℝ ∞ (fun u : ℝ × ℝ => x u.1 u.2) :=
    contDiff_snd.prodMk (hl.comp contDiff_fst)
  have mem : x 0 0 ∈ W := by simpa only [x,l,zero_smul,add_zero] using hi
  have hm : (fun u : ℝ × ℝ => x u.1 u.2) ⁻¹' W ∈ 𝓝 ((0:ℝ),(0:ℝ)) :=
    (ho.preimage hx.continuous).mem_nhds mem
  obtain ⟨I,hI,T,hT,hIT⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨I',hI',oI,iI⟩ := mem_nhds_iff.mp hI
  obtain ⟨T',hT',oT,iT⟩ := mem_nhds_iff.mp hT
  have hmem (s : ℝ) (hs : s ∈ I') (t : ℝ) (ht : t ∈ T') : x s t ∈ W :=
    hIT (show (s,t) ∈ I ×ˢ T from ⟨hI' hs,hT' ht⟩)
  have ds (t : ℝ) : ContDiff ℝ ∞ (fun s => x s t) := contDiff_const.prodMk hl
  have dt (s : ℝ) : ContDiff ℝ ∞ (x s) := contDiff_id.prodMk contDiff_const
  let p := fun s t => D (x s t) (0,v)
  let q := fun s t => D (x s t) (1,0)
  have surf : ClassGeometry.FormSurface Ω I' T' (fun s t => H t (ray C (basePoint C i) v s)) p q := by
    simp only [e]
    refine ⟨oI,oT,?_,?_,?_,?_,?_⟩
    · intro t ht
      apply curve I' (fun s => x s t) (0,v) (fun s hs => hmem s hs t ht) (ds t)
      intro s
      have h : HasDerivAt l v s := by
        simpa only [one_smul] using
          (((hasDerivAt_id' s).smul_const v).const_add (B.c i i))
      exact (hasDerivAt_const s t).prodMk h
    · intro s hs
      apply curve T' (x s) (1,0) (hmem s hs) (dt s)
      exact fun t => (hasDerivAt_id' t).prodMk (hasDerivAt_const t (l s))
    · intro t ht
      exact smooth I' (fun s => x s t) (1,0) (fun s hs => hmem s hs t ht) (ds t)
    · intro s hs
      exact smooth T' (x s) (0,v) (hmem s hs) (dt s)
    · intro c z hz a b
      exact (scalar c z hz a b).comp hx.contDiffOn (fun _ h => hmem _ h.1 _ h.2)
  refine ⟨I',T',p,q,iI,iT,surf,
    smooth I' (fun s => x s 0) (0,v) (fun s hs => hmem s hs 0 iT) (ds 0),?_,?_,?_⟩
  · simp only [q,x,l,zero_smul,add_zero]
  · filter_upwards [oT.mem_nhds iT] with t ht
    unfold spatialSquare
    have result := square_potential (surf.ds t ht) (oI.mem_nhds iI)
    exact result
  · filter_upwards [oI.mem_nhds iI] with s hs
    rw [e]
    exact hj (l s) (hmem s hs 0 iT) v

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
