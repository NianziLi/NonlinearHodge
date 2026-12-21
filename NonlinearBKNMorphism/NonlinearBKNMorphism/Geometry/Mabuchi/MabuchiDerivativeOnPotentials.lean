import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiCurveCalculus

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, Harmonic maps to (ℋ₀,g_{L²}),
   lines 1925–1929 and 2145–2160, used in the proof of Proposition 5.27
   near line 2212. The paper's i∂∂̄ potentials corresponding to our real
   ddᶜ potentials u and v are 2u and 2v. Dividing its covariant derivative
   by two gives the correction -dv(grad u) in our convention.
   We construct the rule directly on curves of Kähler forms.
   The Levi-Civita conditions are tested on smooth fields along curves
   and on the two coordinate directions of arbitrary smooth surfaces.
   The kernel argument records precisely where connectedness is used
   to pass from equality of forms to equality of centered potentials. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

namespace PotentialConnection

/-- The fixed-class condition is equality of periods on oriented closed
    chains of smooth squares, once the reference form represents a class.
    Expanding `sides`, `face` and `squarePoint` gives the four edges in
    the order right minus left minus top plus bottom. The same ordered
    parameters occur in the pullback integral, with directions (1,0)
    and (0,1). Testing against every edge coefficient b expresses the
    vanishing of the full formal boundary. -/
theorem referenceClassByOrientedPeriods (ref A : Forms n Y) :
    let P : Forms n Y → Tile n Y → ℝ := fun G Q =>
      ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
        G Q.chart (Q.param (s,t)) (fderiv ℝ Q.param (s,t) (1,0))
          (fderiv ℝ Q.param (s,t) (0,1))
    H0 ref A ↔
      Kahler ref ∧ Kahler A ∧ (∃ C : CubicalCocycle Y, Represents ref C) ∧
      ∀ (k : ℕ) (w : Fin k → ℝ) (Q : Fin k → Tile n Y),
        (∀ b : (Seg → Y) → ℝ,
          (∑ i, w i *
            ((b (fun t => (Q i).chart.param ((Q i).param (1,t.val))) -
              b (fun t => (Q i).chart.param ((Q i).param (0,t.val)))) -
             (b (fun s => (Q i).chart.param ((Q i).param (s.val,1))) -
              b (fun s => (Q i).chart.param ((Q i).param (s.val,0)))))) = 0) →
        (∑ i, w i * P A (Q i)) = ∑ i, w i * P ref (Q i) := by
  intro P
  have hP (G : Forms n Y) (Q : Tile n Y) : P G Q = area G Q := rfl
  simp only [H0,hP]
  constructor
  · rintro ⟨hr,ha,C,cr,ca⟩
    refine ⟨hr,ha,⟨C,cr⟩,?_⟩
    intro k w Q hb
    have hc : IsCycle w (fun i => face (Q i)) := by
      simpa only [IsCycle,sides,face,squarePoint,t0,t1] using hb
    exact (ca k w Q hc).trans (cr k w Q hc).symm
  · rintro ⟨hr,ha,⟨C,cr⟩,hper⟩
    refine ⟨hr,ha,C,cr,?_⟩
    intro k w Q hc
    exact (hper k w Q hc).trans (cr k w Q hc)

/-- The local density used in the construction of dV is the alternating
    exterior-power coefficient of ωⁿ/n! in the complex orientation.
    Each real coordinate vector eᵢ is followed by J eᵢ = I • eᵢ.
    The denominator accounts for interchanging the two entries of each
    pair and permuting the n pairs. -/
theorem coordinateVolumeInPairedAxes (A : Forms n Y) (c : Patch n Y) :
    let e : Fin n → Coord n := fun i j => if j = i then 1 else 0
    let E : Fin n × Bool → Coord n := fun j =>
      if j.2 = true then Complex.I • e j.1 else e j.1
    coordinateVolume A c =
      ((Measure.pi (fun _ : Fin n × Bool => (volume : Measure ℝ))).restrict
        (complexify ⁻¹' c.dom)).withDensity (fun p =>
          ENNReal.ofReal
            ((∑ σ : Equiv.Perm (Fin n × Bool),
                ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                  ∏ i : Fin n, A c (complexify p)
                    (E (σ (i,false))) (E (σ (i,true)))) /
              ((2 : ℝ)^n * (n.factorial : ℝ)))) := by
  intro e E
  have haxis (j : Fin n × Bool) : axis j = E j := by
    rcases j with ⟨i,b⟩
    funext k
    cases b <;> by_cases hk : k = i <;>
      simp [axis,E,e,hk,Pi.smul_apply,smul_eq_mul]
  simp only [coordinateVolume,volumeCoefficient,haxis]

/-- A two-parameter variation. The two velocities represent the partial
    derivatives of the form. Only the cross-parameter regularity needed
    for differentiating those velocities is required. -/
structure FormSurface (ref : Forms n Y) (S T : Set ℝ)
    (A : ℝ → ℝ → Forms n Y) (u v : ℝ → ℝ → Y → ℝ) : Prop where
  openS : IsOpen S
  openT : IsOpen T
  ds : ∀ t ∈ T, FormCurve ref S (fun s => A s t) (fun s => u s t)
  dt : ∀ s ∈ S, FormCurve ref T (A s) (v s)
  vs : ∀ t ∈ T, SmoothAlong (n := n) S (fun s => v s t)
  ut : ∀ s ∈ S, SmoothAlong (n := n) T (u s)
  regular : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => A p.1 p.2 c z a b) (S ×ˢ T)

/-- Equality of mixed derivatives of the Kähler forms gives equality
    of ddᶜ of the cross derivatives of the two velocity potentials. -/
theorem mixedVelocities {ref : Forms n Y} {S T : Set ℝ}
    {A : ℝ → ℝ → Forms n Y} {u v : ℝ → ℝ → Y → ℝ}
    (H : FormSurface ref S T A u v) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ T) :
    SameTangent (n := n) (timePotential (fun x => v x t) s)
      (timePotential (u s) t) := by
  intro c z hz a b
  let F : ℝ → ℝ → ℝ := fun x y => A x y c z a b
  have ex : (fun x => deriv (F x) t) =ᶠ[𝓝 s]
      (fun x => 2 * ddc (v x t) c z a b) := by
    filter_upwards [H.openS.mem_nhds hs] with x hx
    exact ((H.dt x hx).rate t ht c z hz a b).deriv
  have ey : (fun y => deriv (fun x => F x y) s) =ᶠ[𝓝 t]
      (fun y => 2 * ddc (u s y) c z a b) := by
    filter_upwards [H.openT.mem_nhds ht] with y hy
    exact ((H.ds y hy).rate s hs c z hz a b).deriv
  have hm := mixedTimes (R := F) H.openS H.openT (H.regular c z hz a b) hs ht
  have hx := hasDerivAt_realDDC (H.vs t ht) (H.openS.mem_nhds hs) c z hz a b
  have hy := hasDerivAt_realDDC (H.ut s hs) (H.openT.mem_nhds ht) c z hz a b
  exact hx.deriv.symm.trans
    (ex.deriv_eq.symm.trans (hm.trans (ey.deriv_eq.trans hy.deriv)))

/-- The torsion test in commuting coordinates on a smooth surface.
    Its first conclusion is equality as tangent forms. -/
def TorsionFree (ref : Forms n Y) (B : Correction n Y) : Prop :=
  ∀ (S T : Set ℝ) (A : ℝ → ℝ → Forms n Y) (u v : ℝ → ℝ → Y → ℝ),
    FormSurface ref S T A u v → ∀ s ∈ S, ∀ t ∈ T,
      let p := covariant B (fun x => A x t) (fun x => u x t) (fun x => v x t) s
      let q := covariant B (A s) (v s) (u s) t
      SameTangent (n := n) p q ∧ (ConnectedSpace Y → p = q)

theorem gradientTorsionFree (ref : Forms n Y) : TorsionFree ref gradientAction := by
  intro S T A u v H s hs t ht
  let p := covariant gradientAction (fun x => A x t) (fun x => u x t)
    (fun x => v x t) s
  let q := covariant gradientAction (A s) (v s) (u s) t
  change SameTangent (n := n) p q ∧ (ConnectedSpace Y → p = q)
  have hs' := H.openS.mem_nhds hs
  have ht' := H.openT.mem_nhds ht
  have hv : TangentAlong S (fun x => A x t) (fun x => v x t) :=
    ⟨H.vs t ht,fun x hx => ((H.dt x hx).velocity t ht).2⟩
  have hu : TangentAlong T (A s) (u s) :=
    ⟨H.ut s hs,fun y hy => ((H.ds y hy).velocity s hs).2⟩
  have hp : NormalAt (A s t) p := normalCovariant (H.ds t ht) hv hs'
  have hq : NormalAt (A s t) q := normalCovariant (H.dt s hs) hu ht'
  have hsym : gradientAction (A s t) (u s t) (v s t) =
      gradientAction (A s t) (v s t) (u s t) :=
    gradientSymmetric (T := S) (S := T) (A := fun x => A x t) (C := A s)
      (u := fun x => u x t) (v' := v s) (t := s) (s := t)
      (H.ds t ht) (H.dt s hs) hs ht rfl
  have hc := correctionSmooth (H.dt s hs) ht ((H.ds t ht).velocity s hs).1
  have he : SameTangent (n := n) p q := by
    intro c z hz a b
    change 2 * ddc (timePotential (fun x => v x t) s -
        gradientAction (A s t) (u s t) (v s t)) c z a b =
      2 * ddc (timePotential (u s) t -
        gradientAction (A s t) (v s t) (u s t)) c z a b
    rw [hsym,realDDC_sub (smoothTime (H.vs t ht) hs') hc c z hz a b,
      realDDC_sub (smoothTime (H.ut s hs) ht') hc c z hz a b,
      mixedVelocities H hs ht c z hz a b]
  exact ⟨he,(compareNormal ((H.dt s hs).inClass t ht) hp hq he).2⟩

/-- The Levi-Civita conditions in the form description of ℋ₀.
    A correction acts on the two potential arguments of the affine
    connection. It must descend to tangent forms, preserve centered
    representatives, obey the connection laws, preserve the integral
    metric, and have zero torsion on smooth two-parameter variations. -/
structure IsMabuchiConnection (ref : Forms n Y) (B : Correction n Y) : Prop where
  bilinear : BilinearCorrection B
  intrinsic : ∀ (G : Forms n Y) (p p' q q' : Y → ℝ), H0 ref G →
    SmoothPotential (n := n) p → SmoothPotential (n := n) p' →
    SmoothPotential (n := n) q → SmoothPotential (n := n) q' →
    SameTangent (n := n) p p' → SameTangent (n := n) q q' → B G p q = B G p' q'
  symmetric : ∀ (S T : Set ℝ) (A C : ℝ → Forms n Y) (u v : ℝ → Y → ℝ)
    (s t : ℝ), FormCurve ref S A u → FormCurve ref T C v →
    s ∈ S → t ∈ T → A s = C t → B (A s) (u s) (v t) = B (A s) (v t) (u s)
  regular : ∀ (T : Set ℝ) (A : ℝ → Forms n Y) (u : ℝ → Y → ℝ),
    FormCurve ref T A u → ∀ t ∈ T, ∀ p : Y → ℝ,
      SmoothPotential (n := n) p → SmoothPotential (n := n) (B (A t) (u t) p)
  tangent : ∀ (T : Set ℝ) (A : ℝ → Forms n Y) (u v : ℝ → Y → ℝ),
    FormCurve ref T A u → TangentAlong T A v → ∀ t : ℝ, T ∈ 𝓝 t →
      RepresentsCovariantDerivative B A u v t (covariant B A u v t)
  leibniz : ∀ (T : Set ℝ) (A : ℝ → Forms n Y) (u v w : ℝ → Y → ℝ),
    SmoothAlong (n := n) T v → SmoothAlong (n := n) T w →
    ∀ t : ℝ, T ∈ 𝓝 t → ∀ a : ℝ → ℝ, DifferentiableAt ℝ a t →
      covariant B A u (fun s y => a s * v s y + w s y) t =
        fun y => deriv a t * v t y + a t * covariant B A u v t y + covariant B A u w t y
  metric : ∀ (T : Set ℝ) (A : ℝ → Forms n Y) (u v w : ℝ → Y → ℝ),
    FormCurve ref T A u → SmoothAlong (n := n) T v → SmoothAlong (n := n) T w →
    ∀ t : ℝ, T ∈ 𝓝 t → HasDerivAt (fun s => potentialMetric (A s) (v s) (w s))
      (potentialMetric (A t) (covariant B A u v t) (w t) +
       potentialMetric (A t) (v t) (covariant B A u w t)) t
  torsion : TorsionFree ref B

/-- The index-raised differential gives a metric-compatible torsion-free
    connection on the Kähler-form model. -/
theorem gradientIsMabuchi (ref : Forms n Y) :
    IsMabuchiConnection ref gradientAction := by
  refine ⟨gradientBilinear,?_,?_,?_,?_,?_,?_,gradientTorsionFree ref⟩
  · intro G p p' q q' hG hp hp' hq hq' he hf
    exact gradientRespects hG hp hp' hq hq' he hf
  · intro S T A C u v s t h k hs ht he
    exact gradientSymmetric h k hs ht he
  · intro T A u h t ht p hp
    exact correctionSmooth h ht hp
  · intro T A u v h hv t ht
    exact formDerivative h hv ht
  · intro T A u v w hv hw t ht a ha
    exact covariantLeibniz gradientBilinear A u hv hw ht a ha
  · intro T A u v w h hv hw t ht
    exact metricRule h hv hw ht

end PotentialConnection

open PotentialConnection

/-- Mabuchi differentiation in normalized velocity potentials.

    The same Levi-Civita rule works for all curves in the fixed class.
    Its value is ∂ₜv - dv(grad u), has zero integral, and represents the
    covariant derivative of ddᶜv. The chart identities specify the metric,
    the real dᶜ convention, and the gradient in the formula. On a connected
    fiber this is the unique centered representative. -/
theorem mabuchiDerivativeOnPotentials (ref : Forms n Y) :
    ∃ B : Correction n Y, IsMabuchiConnection ref B ∧
      ∀ (T : Set ℝ) (A : ℝ → Forms n Y) (u v : ℝ → Y → ℝ),
        FormCurve ref T A u → TangentAlong T A v →
        ∀ t : ℝ, T ∈ 𝓝 t →
          let w : Y → ℝ := fun y => deriv (fun s => v s y) t -
            gradientAction (A t) (u t) (v t) y
          covariant B A u v t = w ∧
          NormalAt (A t) w ∧
          RepresentsCovariantDerivative B A u v t w ∧
          (∀ q : Y → ℝ, RepresentsCovariantDerivative B A u v t q →
            (∀ x : Y, ∀ y ∈ connectedComponent x, q y - w y = q x - w x) ∧
            (ConnectedSpace Y → q = w)) ∧
          ∀ (c : Patch n Y) z, z ∈ c.dom →
            let W := field (A t) (u t) c z
            (∀ a b : Coord n, metricOf n (A t c z) a b = A t c z a (Complex.I • b)) ∧
            metricOf n (A t c z) W = fderiv ℝ (u t ∘ c.param) z ∧
            (∀ a : Coord n, A t c z W a = -fderiv ℝ (u t ∘ c.param) z (Complex.I • a)) ∧
            w (c.param z) = deriv (fun s => v s (c.param z)) t -
              fderiv ℝ (v t ∘ c.param) z W := by
  refine ⟨gradientAction,gradientIsMabuchi ref,?_⟩
  intro T A u v h hv t ht
  have ht' : t ∈ T := mem_of_mem_nhds ht
  have hd := curveFacts h ht'
  have hr := formDerivative h hv ht
  refine ⟨rfl,hr.1,hr,?_,?_⟩
  · intro q hq
    exact compareRepresentatives (h.inClass t ht') hq hr
  · intro c z hz
    refine ⟨?_,(hd.2 c z hz).2,?_,?_⟩
    · intro a b
      first
      | rfl
      | rw [metricOf_apply]
    · intro a
      exact (DFunLike.congr_fun (hd.1.contraction c z hz) a).trans
        (dcOne_apply (u t ∘ c.param) z a)
    · have he := action_in_chart hd.1 (patchDiff (smoothSlice hv.1 ht)) c hz
      exact congrArg (fun r : ℝ => deriv (fun s => v s (c.param z)) t - r) he

end ComplexFiberBundle.Geometry.Mabuchi
end
