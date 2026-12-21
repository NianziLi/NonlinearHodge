import NonlinearBKNMorphism.Analysis.HarmonicMaps.RiemannianExponentialBijective
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (C : GeodesicallyComplete g) (h : NPC g)

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma state_source (z b : TM) : z ∈ (extChartAt 𝓘(ℝ,E).tangent b).source ↔
    z.1 ∈ (chartAt E b.1).source := by
  rw [extChartAt_source]
  exact ⟨fun h => h.1,fun h => ⟨h,h,mem_univ _⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma state_init (p : M) (v w : E) :
    extChartAt 𝓘(ℝ,E).tangent (init p v) (init p w) = (chartAt E p p,w) := by
  change (chartAt E p p,tangentCoordChange 𝓘(ℝ,E) p p p w) = (chartAt E p p,w)
  rw [tangentCoordChange_self (mem_extChartAt_source p)]

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma state_init_symm (p : M) (v w : E) :
    (extChartAt 𝓘(ℝ,E).tangent (init p v)).symm (chartAt E p p,w) = init p w := by
  rw [← state_init (E := E) p v w]
  exact (extChartAt 𝓘(ℝ,E).tangent (init p v)).left_inv
    ((state_source _ _).mpr (mem_chart_source E p))

def block (z : TM) : E × E → E × E :=
  fun u => (u.1,chartAt E (C.endpoint z) (C.endpoint ((extChartAt 𝓘(ℝ,E).tangent z).symm u)))

include h

lemma block_smooth (z : TM) :
    ContDiffAt ℝ ∞ (C.block z) (extChartAt 𝓘(ℝ,E).tangent z z) := by
  let e := extChartAt 𝓘(ℝ,E).tangent z
  have hm := e.map_source (mem_extChartAt_source z)
  have hi : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E).tangent ∞ e.symm (e z) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds hm)
  have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (C.endpoint z))
      (C.endpoint (e.symm (e z))) := by
    rw [e.left_inv (mem_extChartAt_source z)]
    exact contMDiffAt_extChartAt (I := 𝓘(ℝ,E))
  exact contDiffAt_fst.prodMk (contMDiffAt_iff_contDiffAt.mp (hb.comp (e z)
    ((C.smooth_endpoint h _).comp (e z) hi)))

lemma block_kernel (z : TM) :
    ∀ u, fderiv ℝ (C.block z) (extChartAt 𝓘(ℝ,E).tangent z z) u = 0 → u = 0 := by
  obtain ⟨p,v⟩ := z
  change E at v
  let b := init p v
  let q := C.exp p v
  let y : E × E := (chartAt E p p,v)
  let F := C.block b
  have hs : ContDiffAt ℝ ∞ F y := by
    have hh := C.block_smooth h (init p v)
    rw [state_init] at hh
    exact hh
  rintro ⟨u,w⟩ hk
  change fderiv ℝ F (extChartAt 𝓘(ℝ,E).tangent (init p v) (init p v)) (u,w) = 0 at hk
  rw [state_init] at hk
  let l : ℝ → E × E := fun t => y + t • (u,w)
  have hl : HasDerivAt l (u,w) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (u,w)).const_add y)
  have hy : l 0 = y := by simp [l]
  have hd : HasDerivAt (F ∘ l) 0 0 := by
    have hF : DifferentiableAt ℝ F (l 0) := hy.symm ▸ hs.differentiableAt (by simp)
    have hh := hF.hasFDerivAt.comp_hasDerivAt 0 hl
    rw [hy,hk] at hh
    exact hh
  have hl₁ : HasDerivAt (fun t => (l t).1) u 0 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hl
  have hd₁ : HasDerivAt (fun t => (l t).1) (0:E) 0 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hd
  have hd₂ : HasDerivAt (fun t => (F (l t)).2) (0:E) 0 :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hd
  have hl₂ : HasDerivAt (fun t => (l t).2) w 0 :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hl
  have hu : u = 0 := hl₁.unique hd₁
  subst u
  have hm : C.exp p v ∈ (chartAt E q).source := mem_chart_source E q
  have he : HasDerivAt ((chartAt E q ∘ C.exp p) ∘ (fun t => (l t).2))
      (fderiv ℝ (chartAt E q ∘ C.exp p) v w) 0 := by
    have hx : DifferentiableAt ℝ (chartAt E q ∘ C.exp p) (l 0).2 := by
      rw [hy]
      exact (C.exp_coord_smooth h p hm).differentiableAt (by simp)
    have hh := hx.hasFDerivAt.comp_hasDerivAt 0 hl₂
    rw [hy] at hh
    exact hh
  have hw : w = 0 := by
    apply C.exp_kernel h p hm
    apply he.unique
    apply hd₂.congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by
      have ha : l t = (chartAt E p p,(l t).2) := by simp [l,y,Prod.mk_add_mk]
      change chartAt E q (C.exp p (l t).2) = chartAt E q
        (C.endpoint ((extChartAt 𝓘(ℝ,E).tangent (init p v)).symm (l t)))
      rw [ha,state_init_symm]
      rfl
  subst w
  rfl

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (C : GeodesicallyComplete g) (h : NPC g)

variable [SimplyConnectedSpace M]

def log (C : GeodesicallyComplete g) (h : NPC g) (p q : M) : E :=
  (C.exp_bijective h p).surjective q |>.choose

lemma exp_log (p q : M) : C.exp p (C.log h p q) = q :=
  ((C.exp_bijective h p).surjective q).choose_spec

lemma log_exp (p : M) (w : E) : C.log h p (C.exp p w) = w :=
  (C.exp_bijective h p).injective (C.exp_log h p _)

/-- We order the arguments as in D(q,p), with p the basepoint. -/
def logLift (a : M × M) : TM := init a.2 (C.log h a.2 a.1)

lemma logLift_spec (a : M × M) :
    (C.logLift h a).1 = a.2 ∧ C.endpoint (C.logLift h a) = a.1 :=
  ⟨rfl, C.exp_log h _ _⟩

lemma logLift_unique {a : M × M} {z : TM} (hp : z.1 = a.2) (hq : C.endpoint z = a.1) :
    C.logLift h a = z := by
  obtain ⟨q,p⟩ := a
  obtain ⟨p',v⟩ := z
  change E at v
  change p' = p at hp
  subst p'
  change C.exp p v = q at hq
  subst q
  change init p (C.log h p (C.exp p v)) = init p v
  rw [C.log_exp]



lemma smooth_logLift : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E).tangent ∞ (C.logLift h) := by
  intro a
  let z := C.logLift h a
  have hp : z.1 = a.2 := rfl
  have hq : C.endpoint z = a.1 := (C.logLift_spec h a).2
  let d := extChartAt 𝓘(ℝ,E).tangent z
  let i := chartAt E z.1
  let j := chartAt E (C.endpoint z)
  let B : M × M → E × E := fun b => (i b.2, j b.1)
  have hi : a.2 ∈ i.source := mem_chart_source E z.1
  have hj : a.1 ∈ j.source := by
    rw [← hq]
    exact mem_chart_source E _
  have hi' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i a.2 :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) hi
  have hj' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j a.1 :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) hj
  have hB : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E × E) ∞ B a :=
    (hi'.comp a contMDiffAt_snd).prodMk_space (hj'.comp a contMDiffAt_fst)
  have hz : z ∈ d.source := mem_extChartAt_source z
  have heq : C.block z (d z) = B a := by
    change (i z.1, j (C.endpoint (d.symm (d z)))) = (i a.2,j a.1)
    rw [d.left_inv hz,hq,hp]
  obtain ⟨e,he,hs,hs'⟩ := local_inverse (C.block_smooth h z) (C.block_kernel h z)
  rw [heq] at hs'
  have hb : B a ∈ e.target := by rw [← heq,← he]; exact e.map_source hs
  have hb' : e.symm (B a) = d z := by rw [← heq,← he]; exact e.left_inv hs
  let Y := e.symm ∘ B
  have hY : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E × E) ∞ Y a := hs'.contMDiffAt.comp _ hB
  have hY' : Y a ∈ d.target := by
    change e.symm (B a) ∈ d.target
    rw [hb']
    exact d.map_source hz
  have hd : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E).tangent ∞ d.symm (Y a) :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds hY')
  let Z := d.symm ∘ Y
  have hZ : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E).tangent ∞ Z a := hd.comp _ hY
  have hza : Z a = z := by
    change d.symm (e.symm (B a)) = z
    rw [hb',d.left_inv hz]
  have hja : C.endpoint (Z a) ∈ j.source := by rwa [hza,hq]
  apply hZ.congr_of_eventuallyEq
  filter_upwards [hB.continuousAt.eventually (e.open_target.eventually_mem hb),
    hY.continuousAt.eventually ((isOpen_extChartAt_target z).eventually_mem hY'),
    continuousAt_snd.eventually (i.open_source.eventually_mem hi),
    continuousAt_fst.eventually (j.open_source.eventually_mem hj),
    ((C.smooth_endpoint h _).comp a hZ).continuousAt.eventually
      (j.open_source.eventually_mem hja)] with b hbe hbd hbi hbj hbj'
  have hdb : d (Z b) = Y b := d.right_inv hbd
  have he' : C.block z (Y b) = B b := by rw [← he]; exact e.right_inv hbe
  apply C.logLift_unique h
  · apply i.injOn ((state_source _ _).mp (d.map_target hbd)) hbi
    exact (congrArg Prod.fst hdb).trans (congrArg Prod.fst he')
  · exact j.injOn hbj' hbj (congrArg Prod.snd he')

lemma smooth_log (p : M) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (C.log h p) := by
  intro q
  let z := C.logLift h (q,p)
  let i := extChartAt 𝓘(ℝ,E).tangent z
  have hi : ContMDiffAt 𝓘(ℝ,E).tangent 𝓘(ℝ,E × E) ∞ i z :=
    contMDiffAt_extChartAt
  have hz : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (fun b => C.logLift h (b,p)) q :=
    (C.smooth_logLift h (q,p)).comp q (contMDiffAt_id.prodMk contMDiffAt_const)
  have hy : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun b => (i (C.logLift h (b,p))).2) q := contDiffAt_snd.contMDiffAt.comp q (hi.comp q hz)
  apply hy.congr_of_eventuallyEq
  exact Eventually.of_forall fun b => by
    change C.log h p b = (extChartAt 𝓘(ℝ,E).tangent (init p (C.log h p q)) (init p (C.log h p b))).2
    rw [state_init]

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
