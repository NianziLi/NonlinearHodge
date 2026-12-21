import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMixedDerivatives

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology Interval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} {U : Set E} {w g : ℝ × E → F} {n : ℕ}

variable {k : ℕ}

/-- Spatial derivative in a fixed direction. -/
def spaceDir (v : E) (w : ℝ × E → F) (p : ℝ × E) : F := spaceD w p v

/-- Order k counts extra spatial differentiations. The resulting fields
must have joint regularity of order n on the open cylinder. -/
def SpatialOrder (I : Set ℝ) (U : Set E) (n : ℕ) : ℕ → (ℝ × E → F) → Prop
  | 0, w => ContDiffOn ℝ n w (I ×ˢ U) ∧
      ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y => w (t,y)) U
  | k+1, w => SpatialOrder I U n k w ∧ ∀ v, SpatialOrder I U n k (spaceDir v w)

theorem SpatialOrder.base (h : SpatialOrder I U n k w) : SpatialOrder I U n 0 w := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

theorem SpatialOrder.slice (h : SpatialOrder I U n k w) (hU : IsOpen U) (t : ℝ)
    (ht : t ∈ I) (x : E) (hx : x ∈ U) : DifferentiableAt ℝ (fun y => w (t,y)) x :=
  ((h.base.2 t ht).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem SpatialOrder.congr (h : SpatialOrder I U n k w) (hU : IsOpen U)
    (he : EqOn g w (I ×ˢ U)) : SpatialOrder I U n k g := by
  induction k generalizing w g with
  | zero =>
    exact ⟨h.1.congr he,fun t ht => (h.2 t ht).congr fun x hx => he ⟨ht,hx⟩⟩
  | succ k ih =>
    refine ⟨ih h.1 he,fun v => ih (h.2 v) ?_⟩
    intro p hp
    have hloc : (fun z => g (p.1,z)) =ᶠ[𝓝 p.2] fun z => w (p.1,z) := by
      filter_upwards [hU.mem_nhds hp.2] with z hz
      exact he ⟨hp.1,hz⟩
    exact congrArg (fun L : E →L[ℝ] F => L v) hloc.fderiv_eq

theorem SpatialOrder.prodMk (h : SpatialOrder I U n k w) {f : ℝ × E → G}
    (hf : SpatialOrder I U n k f) (hU : IsOpen U) :
    SpatialOrder I U n k (fun p => (w p,f p)) := by
  induction k generalizing w f with
  | zero => exact ⟨h.1.prodMk hf.1,fun t ht => (h.2 t ht).prodMk (hf.2 t ht)⟩
  | succ k ih =>
    refine ⟨ih h.1 hf.1,fun v => (ih (h.2 v) (hf.2 v)).congr hU ?_⟩
    intro p hp
    have H := (h.slice hU p.1 hp.1 p.2 hp.2).hasFDerivAt.prodMk
      (hf.slice hU p.1 hp.1 p.2 hp.2).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] F × G => L v) H.fderiv

theorem SpatialOrder.comp (h : SpatialOrder I U n k w) {V : Set F} {N : F → G}
    (hU : IsOpen U) (hV : IsOpen V) (hN : ContDiffOn ℝ ∞ N V)
    (hm : MapsTo w (I ×ˢ U) V) : SpatialOrder I U n k (N ∘ w) := by
  induction k generalizing F with
  | zero =>
    refine ⟨(contDiffOn_infty.mp hN n).comp h.1 hm,?_⟩
    exact fun t ht => hN.comp (h.2 t ht) fun y hy => hm ⟨ht,hy⟩
  | succ k ih =>
    refine ⟨ih h.1 hV hN hm,?_⟩
    intro v
    let Q := V ×ˢ (univ : Set F)
    let H : F × F → G := fun z => fderiv ℝ N z.1 z.2
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ N) V := hN.fderiv_of_isOpen hV (by simp)
    have hH : ContDiffOn ℝ ∞ H Q :=
      (hd.comp (s:=Q) contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd
    have hQ : MapsTo (fun p => (w p,spaceDir v w p)) (I ×ˢ U) Q :=
      fun p hp => ⟨hm hp,mem_univ _⟩
    have hx := ih (h.1.prodMk (h.2 v) hU) (hV.prod isOpen_univ) hH hQ
    refine hx.congr hU ?_
    intro p hp
    have h₁ := (hN.contDiffAt (hV.mem_nhds (hm hp))).differentiableAt (by simp)
    have h₂ := (h.slice hU p.1 hp.1 p.2 hp.2).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] G => L v) (h₁.hasFDerivAt.comp p.2 h₂).fderiv

theorem spatialOrder_static {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    SpatialOrder I U n k (fun p => f p.2) := by
  induction k generalizing f with
  | zero => exact ⟨(contDiffOn_infty.mp hf n).comp contDiffOn_snd (fun _ hp => hp.2),
      fun _ _ => hf⟩
  | succ k ih =>
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    exact ⟨ih hf,fun v => ih (f:=fun x => fderiv ℝ f x v) (hd.clm_apply contDiffOn_const)⟩

theorem spatialOrder_linear [FiniteDimensional ℝ E] {f : ℝ × E → E →L[ℝ] F}
    (hU : IsOpen U)
    (hs : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun y => f (t,y)) U)
    (h : ∀ v, SpatialOrder I U n k (fun p => f p v)) : SpatialOrder I U n k f := by
  induction k generalizing f with
  | zero => exact ⟨contDiffOn_clm_apply.mpr fun v => (h v).1,hs⟩
  | succ k ih =>
    refine ⟨ih hs fun v => (h v).1,?_⟩
    intro v
    apply ih
    · intro t ht
      have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => f (t,y))) U :=
        (hs t ht).fderiv_of_isOpen hU (by simp)
      exact hd.clm_apply contDiffOn_const
    intro z
    refine ((h z).2 v).congr hU ?_
    intro p hp
    have hd := ((hs p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
    let L := ContinuousLinearMap.apply ℝ F z
    exact congrArg (fun A : E →L[ℝ] F => A v)
      (L.hasFDerivAt.comp p.2 hd.hasFDerivAt).fderiv.symm

theorem SpatialOrder.spaceD [FiniteDimensional ℝ E] (h : SpatialOrder I U n (k+1) w)
    (hU : IsOpen U) :
    SpatialOrder I U n k (Parametrix.spaceD w) :=
  spatialOrder_linear hU
    (fun t ht => (h.base.2 t ht).fderiv_of_isOpen hU (by simp)) h.2

/-- All spatial derivatives have joint regularity of order n. -/
def SpatialJets (I : Set ℝ) (U : Set E) (n : ℕ) (w : ℝ × E → F) : Prop :=
  ∀ k, SpatialOrder I U n k w

theorem SpatialJets.dir (h : SpatialJets I U n w) (v : E) :
    SpatialJets I U n (spaceDir v w) := fun k => (h (k+1)).2 v

theorem SpatialJets.derivative [FiniteDimensional ℝ E] (h : SpatialJets I U n w)
    (hU : IsOpen U) : SpatialJets I U n (spaceD w) := fun k => (h (k+1)).spaceD hU

theorem SpatialJets.step [FiniteDimensional ℝ E] [CompleteSpace F]
    (hI : IsOpen I) (hU : IsOpen U)
    (hw : SpatialJets I U n w) (hg : SpatialJets I U n g)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (g (t,x)) t) :
    SpatialJets I U (n+1) w := by
  intro k
  induction k generalizing w g with
  | zero =>
    exact ⟨jointStep hI hU he ((hw 0).slice hU) (hg 0).1 ((hw 1).spaceD hU).1,
      (hw 0).2⟩
  | succ k ih =>
    refine ⟨ih hw hg he,fun v => ih (hw.dir v) (hg.dir v) ?_⟩
    intro t ht x hx
    have hdt := mixedDerivative hI hU he ((hw 0).slice hU) ((hg 0).slice hU)
      (hg 0).1.continuousOn ((hg 1).spaceD hU).1.continuousOn t ht x hx
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t hdt

abbrev SpatialJetSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E × F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)

def spatialJet (w : ℝ × E → F) (p : ℝ × E) : SpatialJetSpace E F :=
  (p.2,w p,spaceD w p,spaceD (spaceD w) p)

/-- Smoothness in space and joint continuity of every spatial derivative
bootstrap to joint smoothness for a smooth second-order evolution law.
Only the values of the law near the attained second jets matter. -/
theorem smoothEvolution [FiniteDimensional ℝ E] [CompleteSpace F]
    (hI : IsOpen I) (hU : IsOpen U) (hw : SpatialJets I U 0 w)
    {V : Set (SpatialJetSpace E F)} {N : SpatialJetSpace E F → F}
    (hV : IsOpen V) (hN : ContDiffOn ℝ ∞ N V)
    (hm : MapsTo (spatialJet w) (I ×ˢ U) V)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x))
      (N (spatialJet w (t,x))) t) :
    ContDiffOn ℝ ∞ w (I ×ˢ U) := by
  have h (n : ℕ) : SpatialJets I U n w := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      apply SpatialJets.step (g:=N ∘ spatialJet w) hI hU ih _ he
      intro k
      have h₁ := ih.derivative hU
      have h₂ := h₁.derivative hU
      have hx : SpatialOrder I U n k (fun p => p.2) :=
        spatialOrder_static (f:=id) hU contDiffOn_id
      have hj : SpatialOrder I U n k (spatialJet w) :=
        hx.prodMk ((ih k).prodMk ((h₁ k).prodMk (h₂ k) hU) hU) hU
      exact hj.comp hU hV hN hm
  exact contDiffOn_infty.mpr fun n => (h n 0).1

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
