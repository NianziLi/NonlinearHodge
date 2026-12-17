import ComplexFiberBundle.Geometry.ParallelTransport.VariationFlow


/-!
# Holomorphicity on the actual fibers

Smoothness and invertibility are those proved by smoothHorizontalTransport.
The Cauchy–Riemann condition is the intertwining of the differential
with the two vertical complex structures in ordinary real fiber charts.
This is the intrinsic formulation of a holomorphic map between the
integrable fibers. All charts and all points are tested, and the
coordinate inverse is constructed on an open slice. The smooth inverse
is the transport in the opposite direction. The converse differentiates
the intertwining identity at the initial time.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold NNReal
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
namespace ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000
universe u

open private chosenHorizontalCurve_spec from ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}

/-- Holomorphicity in the sense of intertwining the given integrable
complex structures on the actual fibers. -/
def FiberHolomorphic (P : ComplexBundle n m Y f) {s t : S}
    (F : FiberAt f s → FiberAt f t) : Prop :=
  SmoothFiberMap (TotalModel n m) (f := f) (s := s) (t := t) F ∧
    ∀ p i j, p.val ∈ (P.chart i).source → (F p).val ∈ (P.chart j).source →
      Preserved (P.J i (P.chart i p.val)) (P.J j (P.chart j (F p).val))
        (fderiv ℝ (fun v => (P.chart j (F (inverseSlice P i p v)).val).2)
          (P.chart i p.val).2)

def FiberBiholomorphic (P : ComplexBundle n m Y f) {s t : S}
    (F : FiberAt f s → FiberAt f t) : Prop :=
  ∃ e : FiberAt f s ≃ FiberAt f t, e.toFun = F ∧ FiberHolomorphic P e.toFun ∧
    FiberHolomorphic P e.invFun

def transport (A : OneZeroConnection P) (hA : CompleteConnection A)
    (γ : ℝ → S) (hg : SmoothBundlePath n γ) :=
  Classical.choose (smoothHorizontalTransport P A hA γ hg)

variable {A : OneZeroConnection P} {γ : ℝ → S}

theorem transport_val (hc : CompleteConnection A) (hg : SmoothBundlePath n γ)
    (a t : TransportTime) (p : FiberAt f (γ a.val)) :
    (transport A hc γ hg a t p).val = chosenHorizontalCurve P A hc γ hg a p t.val :=
  (Classical.choose_spec ((Classical.choose_spec
    (smoothHorizontalTransport P A hc γ hg)).1 a p)).2.2.2 t

def pathFamily (hc : CompleteConnection A) (hg : SmoothBundlePath n γ)
    (a : TransportTime) (p : FiberAt f (γ a.val)) (i : S × Y) :=
  fun v => chosenHorizontalCurve P A hc γ hg a (inverseSlice P i p v)

theorem pathFamily_data (hc : CompleteConnection A) (hg : SmoothBundlePath n γ)
    (a : TransportTime) (p : FiberAt f (γ a.val)) (i : S × Y)
    (hi : p.val ∈ (P.chart i).source) :
    let C := pathFamily hc hg a p i
    let u := (P.chart i p.val).2
    Variation A γ C u ∧ C u a.val = p.val ∧ (∀ w, L P C u i a.val w = w) ∧
      ∀ t : TransportTime, C u t.val = (transport A hc γ hg a t p).val := by
  let C := pathFamily hc hg a p i
  let u := (P.chart i p.val).2
  obtain ⟨D,hD,hu,hu₀,hσ⟩ := realParameters P i p hi
  obtain ⟨hC,hFam⟩ := chosenHorizontalCurve_spec P A hc γ hg a
  refine ⟨⟨Eventually.of_forall (fun v => (hC (inverseSlice P i p v)).2.2),?_⟩,?_,?_,?_⟩
  · intro j t ht hj
    exact realExtension P i j _ hFam hD (inverseSlice P i p) hσ ht hu hj
  · change chosenHorizontalCurve _ _ _ _ _ _ (inverseSlice P i p u) _ = _
    rw [show inverseSlice P i p u = p from hu₀]
    exact (hC p).1
  · have e : Z P C i a.val =ᶠ[𝓝 u] id := by
      filter_upwards [hD.mem_nhds hu] with v hv
      unfold Z C pathFamily
      rw [(hC _).1,(hσ v hv).2]
      rfl
    intro w
    change fderiv ℝ (Z P C i a.val) u w = w
    rw [e.fderiv_eq,fderiv_id]
    rfl
  · intro t
    exact (congrArg (fun q => chosenHorizontalCurve P A hc γ hg a q t.val) hu₀).trans
      (transport_val hc hg a t p).symm

theorem pathFamily_equiv (hc : CompleteConnection A) (hg : SmoothBundlePath n γ)
    (a t : TransportTime) (p : FiberAt f (γ a.val)) (i j : S × Y)
    (hi : p.val ∈ (P.chart i).source) :
    let F := transport A hc γ hg a t
    let C := pathFamily hc hg a p i
    let u := (P.chart i p.val).2
    Preserved (P.J i (P.chart i p.val)) (P.J j (P.chart j (F p).val))
      (fderiv ℝ (fun v => (P.chart j (F (inverseSlice P i p v)).val).2) u) ↔
    Preserved (Jc P C u i a.val) (Jc P C u j t.val) (L P C u j t.val) := by
  obtain ⟨_,h₀,_,h⟩ := pathFamily_data hc hg a p i hi
  let F := transport A hc γ hg a t
  have he : (fun v => (P.chart j (F (inverseSlice P i p v)).val).2) =
      Z P (pathFamily hc hg a p i) j t.val := by
    funext v
    unfold F
    rw [transport_val hc hg]
    rfl
  dsimp only [Jc,L]
  rw [he,h₀,h t]

theorem holomorphic_transport (hc : CompleteConnection A)
    (hg : SmoothBundlePath n γ) (hp : PreservesVerticalJ A)
    (a t : TransportTime) : FiberHolomorphic P (transport A hc γ hg a t) := by
  obtain ⟨e,hef,_,hes,_⟩ := (Classical.choose_spec
    (smoothHorizontalTransport P A hc γ hg)).2.2.2.2 a t
  constructor
  · unfold transport
    rwa [← hef]
  intro p i j hi hj
  apply (pathFamily_equiv hc hg a t p i j hi).mpr
  let C := pathFamily hc hg a p i
  let u := (P.chart i p.val).2
  obtain ⟨h,h₀,hL,hval⟩ := pathFamily_data hc hg a p i hi
  have ha : C u a.val ∈ (P.chart i).source := by rw [show C u a.val = p.val from h₀]; exact hi
  have hv : LinearAtTime P C u (Jc P C u i a.val) a.val := by
    apply (h.inOne i a.property ha _).mpr
    intro v
    rw [hL,hL]
  exact h.propagate hg hp _ a.property hv t.val t.property j ((hval t).symm ▸ hj)

theorem biholomorphic_transport (hc : CompleteConnection A)
    (hg : SmoothBundlePath n γ) (hp : PreservesVerticalJ A)
    (a t : TransportTime) : FiberBiholomorphic P (transport A hc γ hg a t) := by
  obtain ⟨e,hef,hei,_⟩ := (Classical.choose_spec
    (smoothHorizontalTransport P A hc γ hg)).2.2.2.2 a t
  exact ⟨e,hef,hef.symm ▸ holomorphic_transport hc hg hp a t,
    hei.symm ▸ holomorphic_transport hc hg hp t a⟩

theorem recover_defect (hc : CompleteConnection A) (hg : SmoothBundlePath n γ)
    (a : TransportTime) (p : FiberAt f (γ a.val)) (i : S × Y)
    (hi : p.val ∈ (P.chart i).source)
    (hp : ∀ t, FiberHolomorphic P (transport A hc γ hg a t)) (w : Coord m) :
    defect A i (speed n γ i.1 a.val) (P.chart i p.val) w = 0 := by
  let C := pathFamily hc hg a p i
  let u := (P.chart i p.val).2
  obtain ⟨h,h₀,hL,hval⟩ := pathFamily_data hc hg a p i hi
  have ha : C u a.val ∈ (P.chart i).source := by rw [show C u a.val = p.val from h₀]; exact hi
  have near : ∀ᶠ r in 𝓝[timeInterval] a.val, C u r ∈ (P.chart i).source :=
    (h.horizontal.self_of_nhds.1 a.val a.property) ((P.chart i).open_source.mem_nhds ha)
  have holds : ∀ᶠ r in 𝓝[timeInterval] a.val, Preserved (Jc P C u i a.val)
      (Jc P C u i r) (L P C u i r) := by
    filter_upwards [self_mem_nhdsWithin,near] with r hr hj
    let t : TransportTime := ⟨r,hr⟩
    exact (pathFamily_equiv hc hg a t p i i hi).mp
      ((hp t).2 p i i hi ((hval t) ▸ hj))
  obtain ⟨hJ,hV⟩ := h.variationAt i a.property ha
  have he : defect A i (speed n γ i.1 a.val) (P.chart i (C u a.val)) w = 0 :=
    initial (R := Rt A γ C u i) (B := Bt A γ C u i) (J := Jc P C u i)
      (L := L P C u i) a.property hL hJ hV holds w
  rw [show C u a.val = p.val from h₀] at he
  exact he

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
