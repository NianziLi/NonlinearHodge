import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothCscKTransport
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invert a smooth family in the last variable. A differentiable left inverse
for the single central slice suffices for the derivative test. -/
private theorem inverseSlice {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (f : E × Z → Z) (x : E) (u : Z)
    (hf : ContDiffAt ℝ ∞ f (x,u)) (g : Z → Z)
    (hg : DifferentiableAt ℝ g (f (x,u)))
    (he : ∀ᶠ v in 𝓝 u, g (f (x,v)) = v) :
    ∃ w : E × Z → Z, ContDiffAt ℝ ∞ w (x,f (x,u)) ∧ w (x,f (x,u)) = u ∧
      ∀ᶠ q in 𝓝 (x,f (x,u)), f (q.1,w q) = q.2 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := FiniteDimensional.completeSpace ℝ Z
  let F := fun p : E × Z => (p.1,f p)
  let D := fderiv ℝ f (x,u)
  let T := (ContinuousLinearMap.fst ℝ E Z).prod D
  have df : HasFDerivAt f D (x,u) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hF : ContDiffAt ℝ ∞ F (x,u) := contDiffAt_fst.prodMk hf
  have dF : HasFDerivAt F T (x,u) := hasFDerivAt_fst.prodMk df
  have h₁ : HasFDerivAt (fun v : Z => (x,v)) (ContinuousLinearMap.inr ℝ E Z) u :=
    (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
  have h₂ := hg.hasFDerivAt.comp u (df.comp (f := fun v => (x,v)) u h₁)
  have h₃ : (fderiv ℝ g (f (x,u))).comp (D.comp (ContinuousLinearMap.inr ℝ E Z)) =
      ContinuousLinearMap.id ℝ Z :=
    h₂.unique ((hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq he)
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr ?_
    rintro ⟨a,b⟩ hab
    have ha : a = 0 := congrArg Prod.fst hab
    subst a
    have hb : D (0,b) = 0 := congrArg Prod.snd hab
    have heq : fderiv ℝ g (f (x,u)) (D (0,b)) = b :=
      congrArg (fun L : Z →L[ℝ] Z => L b) h₃
    rw [hb,map_zero] at heq
    exact Prod.ext rfl heq.symm
  have ht : Function.Bijective T := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective T.toLinearMap ht).toContinuousLinearEquiv
  have h : HasFDerivAt F (e : E × Z →L[ℝ] E × Z) (x,u) := dF
  let j := hF.toOpenPartialHomeomorph F h (by simp)
  have hy : F (x,u) ∈ j.target := hF.image_mem_toOpenPartialHomeomorph_target h (by simp)
  have hs : ContDiffAt ℝ ∞ j.symm (F (x,u)) := hF.to_localInverse h (by simp)
  have hx : j.symm (F (x,u)) = (x,u) := hF.localInverse_apply_image h (by simp)
  refine ⟨fun q => (j.symm q).2,hs.snd,congrArg Prod.snd hx,?_⟩
  filter_upwards [j.open_target.mem_nhds hy] with q hq
  have hq' : F (j.symm q) = q := j.right_inv hq
  have hfst := congrArg Prod.fst hq'
  change (j.symm q).1 = q.1 at hfst
  exact (congrArg (fun t => f (t,(j.symm q).2)) hfst.symm).trans (congrArg Prod.snd hq')

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [IsManifold 𝓘(ℝ,Coord n) ∞ Y] {U : Set E}

local notation "Z" => Coord n
local notation "IY" => 𝓘(ℝ,Coord n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => (ModelWithCorners.prod IE IY)

/-- A smooth family of biholomorphisms on an open parameter domain has
a jointly smooth inverse family. -/
theorem inverseFamily (hU : IsOpen U) (a : E → Bihol n Y)
    (ha : ContMDiffOn IP IY ∞ (fun z : E × Y => (a z.1).e z.2) (U ×ˢ univ)) :
    ContMDiffOn IP IY ∞ (fun z : E × Y => (a z.1).e.symm z.2) (U ×ˢ univ) := by
  rintro ⟨x,y⟩ ⟨hx,_⟩
  apply ContMDiffAt.contMDiffWithinAt
  let b := (a x).e.symm y
  let c := chartAt Z b
  let d := chartAt Z y
  let u := c b
  let A := fun p : E × Y => (a p.1).e p.2
  let f := fun p : E × Z => d ((a p.1).e (c.symm p.2))
  let g := fun z => c ((a x).e.symm (d.symm z))
  have hb : (a x).e b = y := (a x).e.apply_symm_apply y
  have hx' : (x,b) ∈ U ×ˢ (univ : Set Y) := ⟨hx,mem_univ _⟩
  have hA : ContMDiffAt IP IY ∞ A (x,b) :=
    ha.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hx')
  have hc : u ∈ c.target := c.map_source (mem_chart_source Z b)
  have hu : c.symm u = b := c.left_inv (mem_chart_source Z b)
  have hd : y ∈ d.source := mem_chart_source Z y
  have hci : ContMDiffAt IY IY ∞ c.symm u :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hc)
  have hdf : ContMDiffAt IY IY ∞ d y :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
  have hs : ContMDiffAt 𝓘(ℝ,E × Z) IP ∞ (fun p : E × Z => (p.1,c.symm p.2)) (x,u) :=
    (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
      (hci.comp (f := Prod.snd) (x,u) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
  have hB : ContMDiffAt 𝓘(ℝ,E × Z) IY ∞
      (fun p : E × Z => (a p.1).e (c.symm p.2)) (x,u) := by
    have hm : ContMDiffAt IP IY ∞ A (x,c.symm u) := by rw [hu]; exact hA
    exact hm.comp (x,u) hs
  have hb' : (a x).e (c.symm u) = y := by rw [hu,hb]
  have hf : ContDiffAt ℝ ∞ f (x,u) := by
    have hm : ContMDiffAt IY IY ∞ d ((a x).e (c.symm u)) := by rw [hb']; exact hdf
    exact contMDiffAt_iff_contDiffAt.mp (hm.comp (x,u) hB)
  have h0 : f (x,u) = d y := congrArg d hb'
  have hg : DifferentiableAt ℝ g (f (x,u)) := by
    rw [h0]
    have h := ((a x).invHol y).hasMFDerivAt.2
    have h' : DifferentiableWithinAt ℂ g (Set.range (@id Z)) (d y) :=
      h.differentiableWithinAt
    rw [Set.range_id,differentiableWithinAt_univ] at h'
    exact h'.restrictScalars ℝ
  have he : ∀ᶠ v in 𝓝 u, g (f (x,v)) = v := by
    have ht : ContinuousAt (fun v => (a x).e (c.symm v)) u :=
      (a x).e.continuous.continuousAt.comp hci.continuousAt
    have hm : (a x).e (c.symm u) ∈ d.source := by rw [hb']; exact hd
    filter_upwards [ht.eventually (d.open_source.eventually_mem hm),
      c.open_target.eventually_mem hc] with v hv hv'
    change c ((a x).e.symm (d.symm (d ((a x).e (c.symm v))))) = v
    rw [d.left_inv hv,(a x).e.symm_apply_apply,c.right_inv hv']
  obtain ⟨w,hw,hw0,hw'⟩ := inverseSlice f x u hf g hg he
  rw [h0] at hw hw0 hw'
  let j := fun q : E × Y => (q.1,d q.2)
  have hj : ContMDiffAt IP 𝓘(ℝ,E × Z) ∞ j (x,y) :=
    contMDiffAt_fst.prodMk_space (hdf.comp (x,y) contMDiffAt_snd)
  let r := fun q => c.symm (w (j q))
  have hr : ContMDiffAt IP IY ∞ r (x,y) := by
    have hc' : ContMDiffAt IY IY ∞ c.symm (w (x,d y)) := by rw [hw0]; exact hci
    exact hc'.comp (x,y) ((contMDiffAt_iff_contDiffAt.mpr hw).comp (x,y) hj)
  have hr0 : r (x,y) = b := (congrArg c.symm hw0).trans hu
  have hAr : ContinuousAt (fun q : E × Y => (a q.1).e (r q)) (x,y) := by
    have hm : ContinuousAt A (x,r (x,y)) := by rw [hr0]; exact hA.continuousAt
    exact hm.comp (f := fun q : E × Y => (q.1,r q)) (continuousAt_fst.prodMk hr.continuousAt)
  have hmem : (a x).e (r (x,y)) ∈ d.source := by rw [hr0,hb]; exact hd
  apply hr.congr_of_eventuallyEq
  filter_upwards [hj.continuousAt.eventually hw', hAr.eventually (d.open_source.eventually_mem hmem),
    (continuousAt_snd (p := (x,y))).eventually (d.open_source.eventually_mem hd)] with q hq h₁ h₂
  exact (congrArg (a q.1).e.symm (d.injOn h₁ h₂ hq).symm).trans ((a q.1).e.symm_apply_apply _)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

local notation "Z" => Coord n
local notation "I₀" => Icc (0:ℝ) 1

open private preferred from ComplexFiberBundle.Geometry.KahlerFibrations.KillingFieldTransport

/-- Restrict the isotopy to one time, including either endpoint.
The source and target patches agree with the preferred manifold
charts on their open domains. -/
theorem smooth_slice {W : E → ℝ → Patch n Y → Z → Z}
    {a : E → ℝ → Bihol n Y} (hU : IsOpen U) (ha : SmoothIsotopy U W a)
    {t : ℝ} (ht : t ∈ I₀) :
    ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
      (fun z : E × Y => (a z.1 t).e z.2) (U ×ˢ univ) := by
  let F := fun z : E × Y => (a z.1 t).e z.2
  have hF : ContinuousOn F (U ×ˢ univ) :=
    ha.continuous.comp (f := fun z : E × Y => ((z.1,t),z.2))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨⟨h.1,ht⟩,h.2⟩)
  rintro ⟨b,y⟩ hby
  have hb : b ∈ U := hby.1
  have hc : ContinuousAt F (b,y) := hF.continuousAt ((hU.prod isOpen_univ).mem_nhds hby)
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr ⟨hc,?_⟩
  let e := chartAt Z y
  let f := chartAt Z (F (b,y))
  obtain ⟨c,hc₁,hc₂⟩ := preferred (n := n) y
  obtain ⟨d,hd₁,hd₂⟩ := preferred (n := n) (F (b,y))
  have hey : e y ∈ c.dom := by rw [hc₁]; exact e.map_source (mem_chart_source _ _)
  have hpy : c.param (e y) = y := (hc₂ _ hey).trans (e.left_inv (mem_chart_source _ _))
  have hy' : F (b,y) ∈ chartSet d := by
    have hd : f (F (b,y)) ∈ d.dom := by rw [hd₁]; exact f.map_source (mem_chart_source _ _)
    exact ⟨_,hd,(hd₂ _ hd).trans (f.left_inv (mem_chart_source _ _))⟩
  let T := fun z : E × Z => (z.1,c.param z.2)
  have hT : ContinuousAt T (b,e y) :=
    continuousAt_fst.prodMk ((c.hol _ hey).continuousAt.comp (f := Prod.snd) continuousAt_snd)
  have hFT : ContinuousAt (F ∘ T) (b,e y) := by
    have h : ContinuousAt F (T (b,e y)) := by unfold T; rw [hpy]; exact hc
    exact h.comp hT
  have hnear : ∀ᶠ z in 𝓝 (b,e y), z.1 ∈ U ∧ z.2 ∈ c.dom ∧ (F ∘ T) z ∈ chartSet d := by
    have h : (F ∘ T) (b,e y) ∈ chartSet d := by
      simp only [Function.comp_apply,T,hpy]
      exact hy'
    filter_upwards [(hU.prod c.openDom).mem_nhds (show (b,e y) ∈ U ×ˢ c.dom from ⟨hb,hey⟩),
      hFT.tendsto.eventually (d.openImage.eventually_mem h)] with z hz hz'
    exact ⟨hz.1,hz.2,hz'⟩
  let B := {z : E × Z | z.1 ∈ U ∧ z.2 ∈ c.dom ∧ (F ∘ T) z ∈ chartSet d}
  have hs : ContDiffOn ℝ ∞ (reader d ∘ F ∘ T) B :=
    (ha.smooth c d).comp (f := fun z : E × Z => ((z.1,t),z.2))
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hz.1,ht,hz.2.1,hz.2.2⟩)
  have he : ContDiffAt ℝ ∞ (fun z : E × Z => f (F (z.1,e.symm z.2))) (b,e y) := by
    apply (hs.contDiffAt hnear).congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    have hh := readSpec d hz.2.2
    have ht' : reader d ((F ∘ T) z) ∈ f.target := by rw [← hd₁]; exact hh.1
    have eq : f.symm (reader d ((F ∘ T) z)) = (F ∘ T) z :=
      (hd₂ _ hh.1).symm.trans hh.2.1
    have eq' := (congrArg f eq.symm).trans (f.right_inv ht')
    simp only [Function.comp_apply,T,hc₂ _ hz.2.1] at eq' ⊢
    exact eq'
  exact he.contDiffWithinAt

variable [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ E]

/-- Transport along all radial segments in one open coordinate ball.
The tube for the parameter and time is the inverse image of the
original open set under evaluation of the affine segment. -/
theorem radial_frame
    (hU : IsOpen U) (η : E → Forms n Y)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (fun q : E × Z => η q.1 c q.2) (U ×ˢ c.dom))
    (ho : ∀ b ∈ U, Kahler (η b)) (hL : ∀ b ∈ U, InChernClass L (η b))
    (hc : ∀ b ∈ U, ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (η b c) x = s)
    (x₀ : E) (hx : x₀ ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ a : E → Bihol n Y,
      (∀ x ∈ V, (∃ F, HolLift L (a x) F) ∧ pull (a x) (η x) = η x₀) ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
        (fun z : E × Y => (a z.1).e z.2) (V ×ˢ univ) := by
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hU x₀ hx
  let V := Metric.ball x₀ r
  have hV : IsOpen V := Metric.isOpen_ball
  have hx' : x₀ ∈ V := Metric.mem_ball_self hr
  let ℓ := fun z : E × ℝ => AffineMap.lineMap x₀ z.1 z.2
  let D := ℓ ⁻¹' U
  have hℓ : ContDiff ℝ ∞ ℓ :=
    (contDiff_snd.smul (contDiff_fst.sub contDiff_const)).add contDiff_const
  have hD : IsOpen D := hU.preimage hℓ.continuous
  have ht : V ×ˢ I₀ ⊆ D := fun _ hz =>
    hr' ((convex_ball x₀ r).lineMap_mem hx' hz.1 hz.2)
  let ρ := fun (x : E) (t : ℝ) => η (ℓ (x,t))
  have hs' (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun p : (E × ℝ) × Z => ρ p.1.1 p.1.2 c p.2) (D ×ˢ c.dom) :=
    (hs c).comp (f := fun z : (E × ℝ) × Z => (ℓ z.1,z.2))
      ((hℓ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ h => ⟨h.1,h.2⟩)
  obtain ⟨W,A,hA⟩ := CscK.local_transport (H := L) (η := ρ) hV hD ht hs'
    (fun x t h => ho _ h) (fun _ h _ h' => hL _ (ht ⟨h,h'⟩))
    (fun _ h _ h' => hc _ (ht ⟨h,h'⟩))
  have h1 : (1 : ℝ) ∈ I₀ := right_mem_Icc.mpr zero_le_one
  refine ⟨V,hV,hx',hr',fun x => A x 1,?_,smooth_slice hV hA.flow h1⟩
  intro x h
  refine ⟨(hA.eqns x h).lift 1 h1,?_⟩
  simpa only [ρ,ℓ,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] using
    (hA.eqns x h).pullback 1 h1

/-- For a family of polarized cscK metrics, there are local smoothly
varying polarized isometries from the center, with smooth inverse family. -/
theorem radialTransport
    (hU : IsOpen U) (η : E → Forms n Y)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (fun q : E × Z => η q.1 c q.2) (U ×ˢ c.dom))
    (ho : ∀ b ∈ U, Kahler (η b)) (hL : ∀ b ∈ U, InChernClass L (η b))
    (hc : ∀ b ∈ U, ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (η b c) x = s)
    (x₀ : E) (hx : x₀ ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ a : E → Bihol n Y,
      (∀ x ∈ V, (∃ F, HolLift L (a x) F) ∧ pull (a x) (η x) = η x₀) ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
        (fun z : E × Y => (a z.1).e z.2) (V ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,Z) ∞
        (fun z : E × Y => (a z.1).e.symm z.2) (V ×ˢ univ) := by
  have : IsManifold 𝓘(ℝ,Z) ∞ Y := by
    apply isManifold_of_contDiffOn
    intro e f he hf
    exact ((contDiffGroupoid ∞ 𝓘(ℂ,Z)).compatible he hf).1.restrict_scalars ℝ
  obtain ⟨V,hV,hx',hsub,a,ha,hsm⟩ := radial_frame hU η hs ho hL hc x₀ hx
  exact ⟨V,hV,hx',hsub,a,ha,hsm,inverseFamily hV a hsm⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
