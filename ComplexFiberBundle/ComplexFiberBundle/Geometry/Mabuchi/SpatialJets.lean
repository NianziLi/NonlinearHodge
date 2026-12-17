import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

open Filter
open scoped Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi

/- The coordinate calculus for the inverse orbit map in the proof of
Lemma 5.26. The parameter space has only a topology. Differentiation
always takes place in the spatial variable. -/

def SpatialJets {P E : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (q : P × E) : Prop :=
  match k with
  | 0 => ContinuousAt (fun t : P × E => f t.1 t.2) q
  | j + 1 => ContinuousAt (fun t : P × E => f t.1 t.2) q ∧
      (∀ᶠ t in 𝓝 q, DifferentiableAt ℝ (f t.1) t.2) ∧
      SpatialJets j (fun p => fderiv ℝ (f p)) q
termination_by structural k

namespace SpatialJets

section Topology

variable {P Q X : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace X]

theorem chainAt (p : P) (u : P → Q) (v : Q → X)
    (hu : ContinuousAt u p) (hv : ContinuousAt v (u p)) :
    ContinuousAt (fun t => v (u t)) p :=
  Filter.Tendsto.comp hv hu

theorem through (u : P → Q) {p : P} (hu : ContinuousAt u p)
    {R : Q → Prop} (h : ∀ᶠ y in 𝓝 (u p), R y) :
    ∀ᶠ x in 𝓝 p, R (u x) :=
  (show Tendsto u (𝓝 p) (𝓝 (u p)) from hu).eventually h

theorem here {p : P} {R : P → Prop} (h : ∀ᶠ x in 𝓝 p, R x) : R p :=
  mem_of_mem_nhds h

theorem nearAgain {p : P} {R : P → Prop} (h : ∀ᶠ x in 𝓝 p, R x) :
    ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 x, R y := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp
    (show {x | R x} ∈ 𝓝 p from h)
  filter_upwards [ho.mem_nhds hp] with x hx
  exact Filter.mem_of_superset (ho.mem_nhds hx) hU

theorem alongSlice {q : P × X} {R : P × X → Prop}
    (h : ∀ᶠ t in 𝓝 q, R t) : ∀ᶠ x in 𝓝 q.2, R (q.1,x) :=
  through (fun x : X => (q.1,x)) (p := q.2)
    (continuous_const.prodMk continuous_id).continuousAt h

theorem replaceAt {u v : P → Q} {p : P} (hu : ContinuousAt u p)
    (h : u =ᶠ[𝓝 p] v) : ContinuousAt v p := by
  change Tendsto v (𝓝 p) (𝓝 (v p))
  rw [← h.eq_of_nhds]
  exact (show Tendsto u (𝓝 p) (𝓝 (u p)) from hu).congr' h

/-- The compact tube argument for a family of coordinate tests. -/
theorem compactTestOpen (K : Set X) (hK : IsCompact K)
    (R : P → X → Prop)
    (h : ∀ p, (∀ x ∈ K, R p x) → ∀ x ∈ K,
      ∀ᶠ t in 𝓝 (p,x), R t.1 t.2) :
    IsOpen {p | ∀ x ∈ K, R p x} := by
  classical
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let S : Set (P × X) := {t | R t.1 t.2}
  let e : P × ↥K → P × X := fun t => (t.1,t.2.val)
  have he : Continuous e :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let U := e ⁻¹' interior S
  have ho : IsOpen U := (show IsOpen (interior S) from isOpen_interior).preimage he
  have hc : IsClosed (Prod.fst '' (Uᶜ)) :=
    isClosedMap_fst_of_compactSpace (Uᶜ) ho.isClosed_compl
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  have hm : p ∈ (Prod.fst '' (Uᶜ))ᶜ := by
    rintro ⟨⟨b,x⟩,hbad,heq⟩
    change b = p at heq
    subst b
    have hi : (p,x.val) ∈ interior S :=
      mem_interior_iff_mem_nhds.mpr (h p hp x.val x.property)
    exact hbad hi
  refine Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hm) ?_
  intro b hb x hx
  have hu : (b,(⟨x,hx⟩ : ↥K)) ∈ U := by
    by_contra hn
    exact hb ⟨(b,⟨x,hx⟩),hn,rfl⟩
  have hi : (b,x) ∈ interior S := hu
  exact interior_subset hi

end Topology

section Calculus

variable {P E F G : Type} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : P → E → F} {q : P × E} {k : ℕ}

private theorem step (hv : ContinuousAt (fun t : P × E => f t.1 t.2) q)
    (hd : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ (f t.1) t.2)
    (hj : SpatialJets k (fun p => fderiv ℝ (f p)) q) :
    SpatialJets (k+1) f q :=
  ⟨hv,hd,hj⟩

theorem value (hf : SpatialJets k f q) :
    ContinuousAt (fun t : P × E => f t.1 t.2) q := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1

theorem regular (hf : SpatialJets (k+1) f q) :
    ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ (f t.1) t.2 := hf.2.1

theorem diff (hf : SpatialJets (k+1) f q) :
    SpatialJets k (fun p => fderiv ℝ (f p)) q := hf.2.2

theorem lower (hf : SpatialJets (k+1) f q) : SpatialJets k f q := by
  induction k generalizing F with
  | zero => exact hf.value
  | succ k ih => exact step hf.value hf.regular (ih hf.diff)

theorem congr {g : P → E → F} (hf : SpatialJets k f q)
    (h : ∀ᶠ t in 𝓝 q, f t.1 t.2 = g t.1 t.2) : SpatialJets k g q := by
  induction k generalizing F with
  | zero =>
    exact replaceAt (v := fun t : P × E => g t.1 t.2) hf.value h
  | succ k ih =>
    have hs : ∀ᶠ t in 𝓝 q, f t.1 =ᶠ[𝓝 t.2] g t.1 :=
      (nearAgain h).mono fun _ ht => alongSlice ht
    refine step (replaceAt (v := fun t : P × E => g t.1 t.2) hf.value h)
      ?_ (ih hf.diff ?_)
    · filter_upwards [hf.regular,hs] with t ht he
      exact (ht.hasFDerivAt.congr_of_eventuallyEq he.symm).differentiableAt
    · filter_upwards [hs] with t ht
      exact ht.fderiv_eq

private theorem orderZero (u : E → F) (x : E) :
    iteratedFDeriv ℝ 0 u x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (u x) := rfl

private theorem isoAt (T : F ≃ₗᵢ[ℝ] G) (u : P → F) (p : P) :
    ContinuousAt (fun t => T (u t)) p ↔ ContinuousAt u p := by
  have hd (x y : F) : dist (T x) (T y) = dist x y := by
    have hs : T (x-y) = T x - T y := map_sub T x y
    rw [dist_eq_norm_sub, ← hs, LinearIsometryEquiv.norm_map, dist_eq_norm_sub]
  simp only [ContinuousAt, Metric.tendsto_nhds, hd]

theorem iterZeroAt (u : P → E → F) (z : P → E) (p : P) :
    ContinuousAt (fun t => iteratedFDeriv ℝ 0 (u t) (z t)) p ↔
      ContinuousAt (fun t => u t (z t)) p := by
  simp only [ContinuousAt, Metric.tendsto_nhds, orderZero, dist_eq_norm_sub,
    ← map_sub, LinearIsometryEquiv.norm_map]

theorem iterSuccAt (u : P → E → F) (z : P → E) (p : P) (j : ℕ) :
    ContinuousAt (fun t => iteratedFDeriv ℝ (j+1) (u t) (z t)) p ↔
      ContinuousAt (fun t => iteratedFDeriv ℝ j (fderiv ℝ (u t)) (z t)) p := by
  have h := isoAt (continuousMultilinearCurryRightEquiv' ℝ j E F).symm
    (fun t : P => iteratedFDeriv ℝ j (fderiv ℝ (u t)) (z t)) p
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact h

theorem iterate (hf : SpatialJets k f q) :
    ContinuousAt (fun t : P × E => iteratedFDeriv ℝ k (f t.1) t.2) q := by
  induction k generalizing F with
  | zero =>
    exact (iterZeroAt (fun t : P × E => f t.1) Prod.snd q).mpr hf.value
  | succ k ih =>
    exact (iterSuccAt (fun t : P × E => f t.1) Prod.snd q k).mpr (ih hf.diff)

theorem iterFixedAt (j : ℕ) {u : E → F} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) : ContinuousAt (iteratedFDeriv ℝ j u) x := by
  induction j generalizing F with
  | zero => exact (iterZeroAt (fun _ : E => u) id x).mpr hu.continuousAt
  | succ j ih =>
    exact (iterSuccAt (fun _ : E => u) id x j).mpr (ih (hu.fderiv_right (by simp)))

theorem ofIter (j : ℕ)
    (hs : ∀ᶠ t in 𝓝 q, ContDiffAt ℝ ∞ (f t.1) t.2)
    (hc : ∀ r : ℕ, ContinuousAt
      (fun t : P × E => iteratedFDeriv ℝ r (f t.1) t.2) q) :
    SpatialJets j f q := by
  induction j generalizing F with
  | zero =>
    exact (iterZeroAt (fun t : P × E => f t.1) Prod.snd q).mp (hc 0)
  | succ j ih =>
    refine step ((iterZeroAt (fun t : P × E => f t.1) Prod.snd q).mp (hc 0))
      (hs.mono fun _ ht => ht.differentiableAt (by simp)) (ih ?_ ?_)
    · exact hs.mono fun _ ht => ht.fderiv_right (by simp)
    · intro r
      exact (iterSuccAt (fun t : P × E => f t.1) Prod.snd q r).mp (hc (r+1))

theorem fixed (j : ℕ) {u : E → F}
    (hu : ∀ᶠ x in 𝓝 q.2, ContDiffAt ℝ ∞ u x) :
    SpatialJets j (fun _ : P => u) q := by
  refine ofIter j ?_ ?_
  · exact through Prod.snd continuous_snd.continuousAt hu
  · intro r
    exact chainAt q Prod.snd (iteratedFDeriv ℝ r u) continuous_snd.continuousAt
      (iterFixedAt r (here hu))

theorem reparam {Q : Type} [TopologicalSpace Q] (u : Q → P) (s : Q × E)
    (hu : ContinuousAt u s.1) (hf : SpatialJets k f (u s.1,s.2)) :
    SpatialJets k (fun b => f (u b)) s := by
  let v : Q × E → P × E := fun t => (u t.1,t.2)
  have hv : ContinuousAt v s :=
    (chainAt s Prod.fst u continuous_fst.continuousAt hu).prodMk
      continuous_snd.continuousAt
  induction k generalizing F with
  | zero => exact chainAt s v (fun t => f t.1 t.2) hv hf.value
  | succ k ih =>
    exact step (chainAt s v (fun t => f t.1 t.2) hv hf.value)
      (through v hv hf.regular) (ih hf.diff)

theorem mapLinear (hf : SpatialJets k f q) (L : F →L[ℝ] G) :
    SpatialJets k (fun p x => L (f p x)) q := by
  induction k generalizing F G with
  | zero =>
    exact chainAt q (fun t : P × E => f t.1 t.2) (fun y => L y)
      hf.value L.continuous.continuousAt
  | succ k ih =>
    have hd : SpatialJets k (fun p x => L.comp (fderiv ℝ (f p) x)) q :=
      ih hf.diff (ContinuousLinearMap.compL ℝ E F G L)
    refine step (chainAt q (fun t : P × E => f t.1 t.2) (fun y => L y)
      hf.value L.continuous.continuousAt) ?_ (hd.congr ?_)
    · filter_upwards [hf.regular] with t ht
      exact (L.hasFDerivAt.comp t.2 ht.hasFDerivAt).differentiableAt
    · filter_upwards [hf.regular] with t ht
      exact (L.hasFDerivAt.comp t.2 ht.hasFDerivAt).fderiv.symm

private def pairL (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ((E →L[ℝ] F) × (E →L[ℝ] G)) →L[ℝ] E →L[ℝ] (F × G) :=
  (ContinuousLinearMap.compL ℝ E F (F × G) (ContinuousLinearMap.inl ℝ F G)).comp
      (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) (E →L[ℝ] G)) +
    (ContinuousLinearMap.compL ℝ E G (F × G) (ContinuousLinearMap.inr ℝ F G)).comp
      (ContinuousLinearMap.snd ℝ (E →L[ℝ] F) (E →L[ℝ] G))

private theorem pairL_apply (u : E →L[ℝ] F) (v : E →L[ℝ] G) :
    pairL E F G (u,v) = u.prod v := by
  apply ContinuousLinearMap.ext
  intro x
  change (u x,(0 : G)) + ((0 : F),v x) = (u x,v x)
  apply Prod.ext
  · exact add_zero (u x)
  · exact zero_add (v x)

theorem pair {g : P → E → G} (hf : SpatialJets k f q) (hg : SpatialJets k g q) :
    SpatialJets k (fun p x => (f p x,g p x)) q := by
  induction k generalizing F G with
  | zero => exact hf.value.prodMk hg.value
  | succ k ih =>
    have hd : SpatialJets k
        (fun p x => (fderiv ℝ (f p) x,fderiv ℝ (g p) x)) q := ih hf.diff hg.diff
    have hh := hd.mapLinear (pairL E F G)
    refine step (hf.value.prodMk hg.value) ?_ (hh.congr ?_)
    · filter_upwards [hf.regular,hg.regular] with t ha hb
      exact (ha.hasFDerivAt.prodMk hb.hasFDerivAt).differentiableAt
    · filter_upwards [hf.regular,hg.regular] with t ha hb
      exact (pairL_apply _ _).trans (ha.hasFDerivAt.prodMk hb.hasFDerivAt).fderiv.symm

/-- Smooth postcomposition only requires smoothness at the nearby values
actually visited by the family. -/
theorem post (hf : SpatialJets k f q) (u : F → G)
    (hu : ∀ᶠ t in 𝓝 q, ContDiffAt ℝ ∞ u (f t.1 t.2)) :
    SpatialJets k (fun p x => u (f p x)) q := by
  induction k generalizing F G with
  | zero =>
    exact chainAt q (fun t : P × E => f t.1 t.2) u hf.value (here hu).continuousAt
  | succ k ih =>
    have hd : SpatialJets k (fun p x => fderiv ℝ u (f p x)) q :=
      ih hf.lower (fderiv ℝ u) (hu.mono fun _ ht => ht.fderiv_right (by simp))
    let C : (F →L[ℝ] G) × (E →L[ℝ] F) → E →L[ℝ] G := fun z => z.1.comp z.2
    have hC : ContDiff ℝ ∞ C := contDiff_fst.clm_comp contDiff_snd
    have hj := ih (hd.pair hf.diff) C (Eventually.of_forall fun _ => hC.contDiffAt)
    refine step (chainAt q (fun t : P × E => f t.1 t.2) u hf.value
      (here hu).continuousAt) ?_ (hj.congr ?_)
    · filter_upwards [hf.regular,hu] with t ht hv
      exact ((hv.differentiableAt (by simp)).hasFDerivAt.comp t.2
        ht.hasFDerivAt).differentiableAt
    · filter_upwards [hf.regular,hu] with t ht hv
      exact ((hv.differentiableAt (by simp)).hasFDerivAt.comp t.2
        ht.hasFDerivAt).fderiv.symm

theorem comp {g : P → F → G} (hf : SpatialJets k f q)
    (hg : SpatialJets k g (q.1,f q.1 q.2)) :
    SpatialJets k (fun p x => g p (f p x)) q := by
  induction k generalizing G with
  | zero =>
    exact chainAt q (fun t : P × E => (t.1,f t.1 t.2))
      (fun t : P × F => g t.1 t.2)
      (continuous_fst.continuousAt.prodMk hf.value) hg.value
  | succ k ih =>
    let v : P × E → P × F := fun t => (t.1,f t.1 t.2)
    have hv : ContinuousAt v q := continuous_fst.continuousAt.prodMk hf.value
    have hs : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ (g t.1) (f t.1 t.2) :=
      through v hv hg.regular
    have hd : SpatialJets k (fun p x => fderiv ℝ (g p) (f p x)) q :=
      ih hf.lower hg.diff
    let C : (F →L[ℝ] G) × (E →L[ℝ] F) → E →L[ℝ] G := fun z => z.1.comp z.2
    have hC : ContDiff ℝ ∞ C := contDiff_fst.clm_comp contDiff_snd
    have hj := (hd.pair hf.diff).post C (Eventually.of_forall fun _ => hC.contDiffAt)
    refine step (chainAt q v (fun t : P × F => g t.1 t.2) hv hg.value)
      ?_ (hj.congr ?_)
    · filter_upwards [hf.regular,hs] with t ht hu
      exact (hu.hasFDerivAt.comp t.2 ht.hasFDerivAt).differentiableAt
    · filter_upwards [hf.regular,hs] with t ht hu
      exact (hu.hasFDerivAt.comp t.2 ht.hasFDerivAt).fderiv.symm

end Calculus

section Inversion

variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

open ContinuousLinearMap in
private theorem smoothInverseAt (e : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (e : E →L[ℝ] E) := by
  apply contDiffAt_map_inverse

private theorem inverseData {f g : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f (g x))
    (hfg : f ∘ g =ᶠ[𝓝 x] id) (hgf : g ∘ f =ᶠ[𝓝 (g x)] id) :
    ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
        (fderiv ℝ f (g x)) ∧
      (fderiv ℝ f (g x)).inverse = fderiv ℝ g x := by
  let L := fderiv ℝ f (g x)
  let M := fderiv ℝ g x
  have he : f (g x) = x := hfg.eq_of_nhds
  have hm : HasFDerivAt g M (f (g x)) := by
    rw [he]
    exact hg.hasFDerivAt
  have hr : L.comp M = ContinuousLinearMap.id ℝ E :=
    (hf.hasFDerivAt.comp x hg.hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq hfg)
  have hl : M.comp L = ContinuousLinearMap.id ℝ E :=
    (hm.comp (g x) hf.hasFDerivAt).unique
      ((hasFDerivAt_id (g x)).congr_of_eventuallyEq hgf)
  let e : E ≃L[ℝ] E :=
    { toFun := L
      invFun := M
      left_inv := fun v => congrArg (fun A : E →L[ℝ] E => A v) hl
      right_inv := fun v => congrArg (fun A : E →L[ℝ] E => A v) hr
      map_add' := fun v w => map_add L v w
      map_smul' := fun c v => map_smul L c v
      continuous_toFun := L.continuous
      continuous_invFun := M.continuous }
  refine ⟨smoothInverseAt e,?_⟩
  change ContinuousLinearMap.inverse (e : E →L[ℝ] E) = (e.symm : E →L[ℝ] E)
  simp

/-- Differentiating the inverse identities recursively gives all spatial
jets of a continuous family of local inverses. -/
theorem ofInverse {f g : P → E → E} {q : P × E} (k : ℕ)
    (hc : ContinuousAt (fun t : P × E => g t.1 t.2) q)
    (hf : ∀ j, SpatialJets j f (q.1,g q.1 q.2))
    (h : ∀ᶠ t in 𝓝 q, DifferentiableAt ℝ (g t.1) t.2 ∧
      DifferentiableAt ℝ (f t.1) (g t.1 t.2) ∧
      f t.1 ∘ g t.1 =ᶠ[𝓝 t.2] id ∧
      g t.1 ∘ f t.1 =ᶠ[𝓝 (g t.1 t.2)] id) :
    SpatialJets k g q := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    have hv := h.mono fun _ ht => inverseData ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    have hd := ih.comp (hf (k+1)).diff
    have hi := hd.post (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (hv.mono fun _ ht => ht.1)
    exact step hc (h.mono fun _ ht => ht.1) (hi.congr (hv.mono fun _ ht => ht.2))

end Inversion
end SpatialJets
end ComplexFiberBundle.Geometry.Mabuchi
end
