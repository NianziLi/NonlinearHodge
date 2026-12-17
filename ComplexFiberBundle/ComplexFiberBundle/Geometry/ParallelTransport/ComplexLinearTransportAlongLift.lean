import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedHorizontalField
import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation
import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalColumnDerivatives

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, §3.2, proof of Lemma 3.15 (lem:hol_parallel_transport).

This is the propagation step along one horizontal lift. On each adapted
arc the Wirtinger equation is homogeneous at the reference initial
coordinate. Restarting the smooth flow gives the local bounds for Grönwall
uniqueness. Interval concatenation then composes the real differentials
through the complex-linear changes of fiber coordinates.

The imported geometric conventions are those of HorizontalLiftThroughAnyTime,
lines 51–93 and 221–323. ComplexBundle has a surjective projection, open
base patches, real smooth product trivializations over their entire inverse
images, and a smooth vertical J. Its square is minus the identity, it
intertwines the actual vertical changes of coordinates, and its vertical
Nijenhuis tensor vanishes. The typical fiber carries a real smooth atlas.
No identification of its varying vertical complex structures by the real
trivializations is required.

OneZeroConnection consists of smooth complex lift matrices, with projection
of the doubled positive tangent equal to (b, -I b), and compatibility
under the real differentials of the base and total coordinate changes.
The lemmas below identify its associated real equation and its adapted
vertical component directly with these matrices. Completeness quantifies
over smooth base paths and starting points in the fiber at zero.

SmoothBundlePath is the closed-interval smooth path convention imported
from SmoothHorizontalTransport. It uses local smooth extensions of real
base coordinate representatives, including at both endpoints. The same
path predicate and the same chosen lifts occur in the imported horizontal
Wirtinger variation theorem. All restrictions of time below are within
the original unit interval.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open NzLean.HolomorphicConnections.RealBundleTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.ParallelTransport

universe u
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

namespace LiftLinearity

abbrev originTime : TransportTime := ⟨0,le_rfl,zero_le_one⟩

private theorem timeSubset (a b : TransportTime) : Icc a.val b.val ⊆ timeInterval :=
  fun _ hr => ⟨a.property.1.trans hr.1,hr.2.trans b.property.2⟩

/-- Concatenation for a neighborhood cover of a compact interval.
The supremum of reachable times is reached by one local step from its
left. A further step would contradict its maximality. -/
private theorem intervalPropagation {b : ℝ} (hb : 0 ≤ b) (Q : ℝ → Prop)
    (h0 : Q 0)
    (step : ∀ r ∈ Icc (0 : ℝ) b, ∃ δ : ℝ, 0 < δ ∧
      ∀ a d : ℝ, a ∈ Icc (0 : ℝ) b → d ∈ Icc (0 : ℝ) b →
        r - δ < a → d < r + δ → a < d → Q a → Q d) : Q b := by
  rcases hb.eq_or_lt with he | hpos
  · rw [← he]
    exact h0
  let D := {r : ℝ | r ∈ Icc (0 : ℝ) b ∧ Q r}
  have hzero : (0 : ℝ) ∈ D := ⟨⟨le_rfl,hpos.le⟩,h0⟩
  have hn : D.Nonempty := ⟨0,hzero⟩
  have hbd : BddAbove D := ⟨b,fun _ hr => hr.1.2⟩
  let r := sSup D
  have hr0 : 0 ≤ r := le_csSup hbd hzero
  have hrb : r ≤ b := csSup_le hn (fun _ hr => hr.1.2)
  have hr : r ∈ Icc (0 : ℝ) b := ⟨hr0,hrb⟩
  obtain ⟨δ,hδ,hs⟩ := step r hr
  have hex : ∃ a ∈ D, r - δ < a := by
    by_contra h
    have hle : r ≤ r - δ := csSup_le hn
      (fun a ha => le_of_not_gt (fun hgt => h ⟨a,ha,hgt⟩))
    linarith
  obtain ⟨a,ha,hra⟩ := hex
  have har : a ≤ r := le_csSup hbd ha
  have hqr : Q r := by
    rcases har.eq_or_lt with e | e
    · exact Eq.mp (congrArg Q e) ha.2
    · exact hs a r ha.1 hr hra (by linarith) e ha.2
  rcases hrb.eq_or_lt with e | e
  · exact Eq.mp (congrArg Q e) hqr
  let y := min b (r + δ / 2)
  have hry : r < y := lt_min e (by linarith)
  have hy : y ∈ Icc (0 : ℝ) b := ⟨hr0.trans hry.le,min_le_left _ _⟩
  have hδy : y ≤ r + δ / 2 := min_le_right _ _
  have hyD : y ∈ D := ⟨hy,hs r y hr hy (by linarith) (by linarith) hry hqr⟩
  exact (hry.not_ge (le_csSup hbd hyD)).elim

variable (P : ComplexBundle n m Y f) (A : OneZeroConnection P)

/-- SmoothHorizontalTransport, lines 46–68. Every path on the closed
unit interval has a real-line representative. For every such representative,
smoothness means precisely continuity on the interval and local smooth
coordinate extensions there, including at the endpoints. Values outside
the interval are immaterial. The extension test implies the smoothness
test used in the definition of completeness. -/
theorem closedIntervalPathCriterion (q : TransportTime → S) :
    (∃ δ : ℝ → S, q = (fun t : TransportTime => δ t.val)) ∧
    ∀ δ : ℝ → S, q = (fun t : TransportTime => δ t.val) →
      (SmoothBundlePath n δ → SmoothBase n δ) ∧
      (SmoothBundlePath n δ ↔
        Continuous q ∧
        ∀ (s : S) (t : TransportTime), q t ∈ (chartAt (Coord n) s).source →
          ∃ (D : Set ℝ) (σ : ℝ → Coord n), IsOpen D ∧ t.val ∈ D ∧
            ContDiffOn ℝ ∞ σ D ∧
            ∀ r : TransportTime, r.val ∈ D →
              chartAt (Coord n) s (q r) = σ r.val) := by
  constructor
  · classical
    refine ⟨fun r => if hr : r ∈ timeInterval then q ⟨r,hr⟩ else q originTime,?_⟩
    funext t
    simp only [dif_pos t.property]
  · intro δ hq
    subst q
    refine ⟨fun h => SmoothBundlePath.smoothBase h,?_⟩
    constructor
    · intro h
      refine ⟨continuousOn_iff_continuous_domRestrict.mp h.1,?_⟩
      intro s t hs
      obtain ⟨D,σ,hD,htD,hσ,he⟩ := h.2 s t.val t.property hs
      exact ⟨D,σ,hD,htD,hσ,fun r hr => he ⟨hr,r.property⟩⟩
    · rintro ⟨hc,h⟩
      refine ⟨?_,?_⟩
      · apply continuousOn_iff_continuous_domRestrict.mpr
        exact hc
      · intro s t ht hs
        obtain ⟨D,σ,hD,htD,hσ,he⟩ := h s ⟨t,ht⟩ hs
        refine ⟨D,σ,hD,htD,hσ,?_⟩
        intro r hr
        exact he ⟨r,hr.2⟩ hr.1

/-- ParallelTransportAlongPaths, lines 32–48, defines velocity by
`derivWithin` and SmoothInChart by differentiability of all its iterates.
These are the two coordinate tests in CompleteConnection. In particular
all successive derivatives at the endpoints are taken within [0,1]. -/
theorem withinDerivativeCriteria (δ : ℝ → S) (c : ℝ → X) :
    let J := Icc (0 : ℝ) 1
    (SmoothBase n δ ↔ ContinuousOn δ J ∧
      ∀ s : S, ∀ t ∈ J, δ t ∈ (chartAt (Coord n) s).source →
        ∀ j : ℕ, DifferentiableWithinAt ℝ
          (iteratedDerivWithin j (fun r => chartAt (Coord n) s (δ r)) J) J t) ∧
    (SmoothTotal P c ↔ ContinuousOn c J ∧
      ∀ t ∈ J, ∀ i : S × Y, c t ∈ (P.chart i).source →
        ∀ j : ℕ, DifferentiableWithinAt ℝ
          (iteratedDerivWithin j (fun r => P.chart i (c r)) J) J t) := by
  constructor
  · exact smoothBase_iff_chartDerivatives n δ
  · simp only [SmoothTotal,smoothInChart_iff_timeDerivatives,timeInterval]

/-- HorizontalLiftThroughAnyTime, lines 29–34 and 128–183. The second
factor of the complexified real tangent has conjugate scalar action.
The positive lift therefore has two independent complex-linear blocks,
with conjugation on the input of the second block. Every such pair is
represented by a lift matrix. -/
theorem positiveBlocksCriterion
    (H : Coord n → TotalModel n m × TotalModel n m) :
    (∃ M : (Coord n × Coord n) →L[ℂ] TotalModel n m, positive M = H) ↔
      ∃ U V : Coord n →L[ℂ] TotalModel n m,
        ∀ b : Coord n, H b = (U b,V (star b)) := by
  constructor
  · rintro ⟨M,rfl⟩
    exact ⟨M.comp (ContinuousLinearMap.inl ℂ (Coord n) (Coord n)),
      M.comp (ContinuousLinearMap.inr ℂ (Coord n) (Coord n)),fun _ => rfl⟩
  · rintro ⟨U,V,h⟩
    exact ⟨combineBlocks U V,
      funext fun b => (positive_combineBlocks U V b).trans (h b).symm⟩

/-- HorizontalLiftThroughAnyTime, lines 173–190 and 214–238. For a
positive pair (u,v), its doubled real and imaginary parts are
(u+v,I(v-u)). Thus the positive base tangent projects to (b,-I b).
Here W expands doubledParts applied to positive. The two directions
check precisely smoothness, projection and the change-of-coordinates
law using the actual real derivatives of the projection and overlaps. -/
theorem connectionMatrixCriterion
    (C : S × Y → TotalModel n m → (Coord n × Coord n) →L[ℂ] TotalModel n m) :
    let W (i : S × Y) (x : X) (b : Coord n) :=
      let M := C i (P.chart i x)
      (M (b,0) + M (0,star b),Complex.I • (M (0,star b) - M (b,0)))
    (∃ B : OneZeroConnection P, B.coeff = C) ↔
      (∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
        ContDiffAt ℝ ∞ (C i) (P.chart i x)) ∧
      (∀ (i : S × Y) (x : X), x ∈ (P.chart i).source → ∀ b : Coord n,
        let d := fderiv ℝ (fun z => chartAt (Coord n) i.1 (f ((P.chart i).symm z)))
          (P.chart i x)
        (d (W i x b).1,d (W i x b).2) = (b,-(Complex.I • b))) ∧
      (∀ (i j : S × Y) (x : X), x ∈ (P.chart i).source →
        x ∈ (P.chart j).source → ∀ b : Coord n,
        let T := fderiv ℝ (fun z => P.chart j ((P.chart i).symm z)) (P.chart i x)
        let D := fderiv ℝ (fun z =>
          chartAt (Coord n) j.1 ((chartAt (Coord n) i.1).symm z))
          (chartAt (Coord n) i.1 (f x))
        W j x (D b) = (T (W i x b).1,T (W i x b).2)) := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨B.smooth,B.projects,B.compatible⟩
  · rintro ⟨hs,hp,hc⟩
    exact ⟨⟨C,hs,hp,hc⟩,rfl⟩

/-- AdaptedHorizontalField, lines 161–187. An arbitrary open coordinate
pair gives an adapted chart exactly when it respects the projection,
has holomorphic base changes and smooth real total changes in both
directions, and carries the vertical complex structure to multiplication
by I. The construction preserves the given chart domains, so the arc
cover in Lemma 3.15 requires no additional restriction of its charts. -/
theorem adaptedChartCriterion
    (d : OpenPartialHomeomorph S (Coord n))
    (e : OpenPartialHomeomorph X (TotalModel n m)) :
    (∃ K : AdaptedBundleChart P, K.base = d ∧ K.total = e) ↔
      (∀ x ∈ e.source, f x ∈ d.source ∧ (e x).1 = d (f x)) ∧
      (∀ (s y : S), y ∈ d.source → y ∈ (chartAt (Coord n) s).source →
        DifferentiableAt ℂ (fun z => chartAt (Coord n) s (d.symm z)) (d y) ∧
        DifferentiableAt ℂ (fun z => d ((chartAt (Coord n) s).symm z))
          (chartAt (Coord n) s y)) ∧
      (∀ x ∈ e.source,
        ContDiffAt ℝ ∞ (fun z => e ((chartAt (TotalModel n m) x).symm z))
          (chartAt (TotalModel n m) x x) ∧
        ContDiffAt ℝ ∞ (fun z => chartAt (TotalModel n m) x (e.symm z)) (e x)) ∧
      (∀ (i : S × Y) (x : X), x ∈ (P.chart i).source → x ∈ e.source →
        ∀ v : Coord m,
          let T := fderiv ℝ (fun z => e ((P.chart i).symm z)) (P.chart i x)
          T (0,P.J i (P.chart i x) v) = (0,Complex.I • (T (0,v)).2)) := by
  constructor
  · rintro ⟨K,rfl,rfl⟩
    exact ⟨fun x hx => ⟨K.base_source x hx,K.projection x hx⟩,
      K.base_changes,K.smooth_coordinates,K.vertical_complex⟩
  · rintro ⟨hp,hb,hs,hJ⟩
    exact ⟨⟨d,e,fun x hx => (hp x hx).1,fun x hx => (hp x hx).2,hb,hs,hJ⟩,rfl,rfl⟩

/-- The real lift evaluates the original coefficient matrix on the real
diagonal. This is the realBlock used by OneZeroConnection.toReal. -/
theorem realLiftDiagonal (i : S × Y) (z : TotalModel n m) (b : Coord n) :
    A.toReal.lift i z b = A.coeff i z (b,star b) := by
  rfl

/-- The imported horizontality predicate agrees with the coordinate ODE
using the original matrix on (b, conjugate b). LiftEquation includes
continuity, the projection equality, and the derivative in every bundle
chart containing the point. -/
theorem horizontalEquationInCoordinates (δ : ℝ → S) (J : Set ℝ) (c : ℝ → X) :
    IsHorizontalOn A δ J c ↔
      LiftEquation P (fun i z b => A.coeff i z (b,star b)) δ J c := by
  rw [horizontal_iff]
  unfold HorizontalOn
  simp only [realLiftDiagonal]

/-- In particular completeness asks for existence of these very curves,
with the sole initial condition at time zero. -/
theorem completenessInCoordinates :
    CompleteConnection A ↔
      ∀ δ : ℝ → S, SmoothBase n δ → ∀ y : X, f y = δ 0 →
        ∃ c : ℝ → X, c 0 = y ∧ SmoothTotal P c ∧
          LiftEquation P (fun i z b => A.coeff i z (b,star b)) δ timeInterval c := by
  constructor
  · intro h δ hδ y hy
    obtain ⟨c,h₀,hs,hh⟩ := h δ hδ y hy
    exact ⟨c,h₀,hs,(horizontalEquationInCoordinates P A δ timeInterval c).mp hh⟩
  · intro h δ hδ y hy
    obtain ⟨c,h₀,hs,hh⟩ := h δ hδ y hy
    exact ⟨c,h₀,hs,(horizontalEquationInCoordinates P A δ timeInterval c).mpr hh⟩

/-- AdaptedHorizontalField, lines 221–240. Change the base velocity to
an arbitrary real bundle chart through x, take the real lift there, then
change the entire lifted tangent to the adapted chart before taking its
vertical component. This identifies the map decomposed into the two
coefficient columns used in VanishingColumns. -/
theorem adaptedLiftFromCoefficients (K : AdaptedBundleChart P)
    (x : X) (hx : x ∈ K.total.source) (i : S × Y)
    (hi : x ∈ (P.chart i).source) (v : Coord n) :
    let b := transitionD K.base (chartAt (Coord n) i.1) (f x) v
    verticalLiftInChart A K (K.total x) v =
      (transitionD (P.chart i) K.total x
        (A.coeff i (P.chart i x) (b,star b))).2 := by
  exact verticalLiftInChart_apply A K x hx i hi v

variable (hA : CompleteConnection A) (γ : ℝ → S) (hγ : SmoothBundlePath n γ)

/-- The transport selected by the smooth horizontal transport theorem.
Its curves are those used in the Wirtinger variation theorem. -/
def transport (a b : TransportTime) (p : FiberAt f (γ a.val)) :
    FiberAt f (γ b.val) := (smoothHorizontalTransport P A hA γ hγ).choose a b p

theorem transportEval (a b : TransportTime) (p : FiberAt f (γ a.val)) :
    (transport P A hA γ hγ a b p).val =
      chosenHorizontalCurve P A hA γ hγ a p b.val :=
  ((smoothHorizontalTransport P A hA γ hγ).choose_spec.1 a p).choose_spec.2.2.2 b

theorem transportId (a : TransportTime) : transport P A hA γ hγ a a = id :=
  (smoothHorizontalTransport P A hA γ hγ).choose_spec.2.2.1 a

theorem transportComp (a b d : TransportTime) :
    transport P A hA γ hγ b d ∘ transport P A hA γ hγ a b =
      transport P A hA γ hγ a d :=
  (smoothHorizontalTransport P A hA γ hγ).choose_spec.2.2.2.1 a b d

/-- The actual chosen transport curve satisfies the real coordinate
horizontal equation of the given connection. -/
theorem curveEquation (a : TransportTime) (p : FiberAt f (γ a.val)) :
    LiftEquation P (fun i z b => A.coeff i z (b,star b)) γ timeInterval
      (chosenHorizontalCurve P A hA γ hγ a p) := by
  have hh : IsHorizontalOn A γ timeInterval
      (chosenHorizontalCurve P A hA γ hγ a p) :=
    ((smoothHorizontalTransport P A hA γ hγ).choose_spec.1 a p).choose_spec.2.2.1
  exact (horizontalEquationInCoordinates P A γ timeInterval _).mp hh

theorem curveContinuous (a : TransportTime) (p : FiberAt f (γ a.val)) :
    ContinuousOn (chosenHorizontalCurve P A hA γ hγ a p) timeInterval :=
  (curveEquation P A hA γ hγ a p).1

theorem restart (a b : TransportTime) (p : FiberAt f (γ a.val))
    (r : ℝ) (hr : r ∈ timeInterval) :
    chosenHorizontalCurve P A hA γ hγ b (transport P A hA γ hγ a b p) r =
      chosenHorizontalCurve P A hA γ hγ a p r := by
  let d : TransportTime := ⟨r,hr⟩
  calc
    _ = (transport P A hA γ hγ b d (transport P A hA γ hγ a b p)).val :=
      (transportEval P A hA γ hγ b d _).symm
    _ = (transport P A hA γ hγ a d p).val :=
      congrArg Subtype.val (congrFun (transportComp P A hA γ hγ a b d) p)
    _ = _ := transportEval P A hA γ hγ a d p

private theorem curveProjection (a : TransportTime) (p : FiberAt f (γ a.val))
    (r : ℝ) (hr : r ∈ timeInterval) :
    f (chosenHorizontalCurve P A hA γ hγ a p r) = γ r :=
  ((curveEquation P A hA γ hγ a p).2 r hr).1

/-- Recover a bound from the smooth flow without imposing a bound on the
connection away from the reference arc. -/
private theorem shortBound (a b : TransportTime) (hab : a.val < b.val)
    (p : FiberAt f (γ a.val)) (K : AdaptedBundleChart P)
    (hstay : ∀ r ∈ Icc a.val b.val,
      chosenHorizontalCurve P A hA γ hγ a p r ∈ K.total.source) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝[Icc a.val b.val] a.val,
      ‖fderiv ℝ (horizontalField A K γ r)
        (K.total (chosenHorizontalCurve P A hA γ hγ a p r)).2‖ ≤ M := by
  obtain ⟨V,σ,hV,hu,hσ,hdata,_,hsm,_⟩ :=
    horizontalWirtingerVariation P A hA γ hγ a b hab p K hstay
  let u := (K.total p.val).2
  let Z (r : ℝ) (z : Coord m) :=
    (K.total (chosenHorizontalCurve P A hA γ hγ a (σ z) r)).2
  let F := horizontalField A K γ
  have hi (z : Coord m) (hz : z ∈ V) : Z a.val z = z :=
    (hdata z hz).2.2.2.2.2.1
  have ho (r : ℝ) (hr : r ∈ Icc a.val b.val) (z : Coord m) (hz : z ∈ V) :
      DifferentiableAt ℝ (F r) (Z r z) ∧
      HasDerivWithinAt (fun s => Z s z) (F r (Z r z)) (Icc a.val b.val) r :=
    ((hdata z hz).2.2.2.2.2.2 r hr).2.2.2
  have he : σ u = p := hσ
  have hZ (r : ℝ) : Z r u =
      (K.total (chosenHorizontalCurve P A hA γ hγ a p r)).2 := by
    unfold Z
    rw [he]
  obtain ⟨M,hM⟩ := initialFlowBound (Z := Z) (F := F) (u := u)
    hab hV hu hi ho hsm
  refine ⟨M,?_⟩
  filter_upwards [hM] with r hr
  rw [hZ r] at hr
  exact hr

/-- Propagation on a nondegenerate closed interval in one adapted chart. -/
theorem onAdaptedArc (a b : TransportTime) (hab : a.val < b.val)
    (p : FiberAt f (γ a.val)) (K : AdaptedBundleChart P)
    (hstay : ∀ r ∈ Icc a.val b.val,
      chosenHorizontalCurve P A hA γ hγ a p r ∈ K.total.source)
    (hcols : ∀ r ∈ Icc a.val b.val,
      VanishingColumns A K (chosenHorizontalCurve P A hA γ hγ a p r)) :
    Preserves P (transport P A hA γ hγ a b) p := by
  obtain ⟨V,σ,hV,hu,hσ,hdata,_,hsm,hvar⟩ :=
    horizontalWirtingerVariation P A hA γ hγ a b hab p K hstay
  let J := Icc a.val b.val
  let c := chosenHorizontalCurve P A hA γ hγ a p
  let u := (K.total p.val).2
  let Z (r : ℝ) (z : Coord m) :=
    (K.total (chosenHorizontalCurve P A hA γ hγ a (σ z) r)).2
  let F := horizontalField A K γ
  let D (r : ℝ) := fderiv ℝ (F r) (K.total (c r)).2
  have hb : b.val ∈ J := ⟨hab.le,le_rfl⟩
  have he : σ u = p := hσ
  have hZu (r : ℝ) : Z r u = (K.total (c r)).2 :=
    congrArg (fun q : FiberAt f (γ a.val) =>
      (K.total (chosenHorizontalCurve P A hA γ hγ a q r)).2) he
  have hF (r : ℝ) (hr : r ∈ J) : ComplexAt (F r) (Z r u) := by
    have hd : DifferentiableAt ℝ (F r) (Z r u) :=
      ((hdata u hu).2.2.2.2.2.2 r hr).2.2.2.1
    rw [hZu r] at hd ⊢
    exact linearHorizontalField A K γ r (c r) (hstay r hr)
      (curveProjection P A hA γ hγ a p r (timeSubset a b hr)) (hcols r hr) hd
  have hD (s : ℝ) (hs : s ∈ Ico a.val b.val) :
      ∃ M : ℝ, ∀ᶠ r in 𝓝[Icc s b.val] s, ‖D r‖ ≤ M := by
    let d : TransportTime := ⟨s,timeSubset a b (Ico_subset_Icc_self hs)⟩
    let y := transport P A hA γ hγ a d p
    have hsame (r : ℝ) (hr : r ∈ Icc d.val b.val) :
        chosenHorizontalCurve P A hA γ hγ d y r = c r :=
      restart P A hA γ hγ a d p r (timeSubset d b hr)
    have hd (r : ℝ) (hr : r ∈ Icc d.val b.val) :
        chosenHorizontalCurve P A hA γ hγ d y r ∈ K.total.source := by
      rw [hsame r hr]
      exact hstay r ⟨hs.1.trans hr.1,hr.2⟩
    obtain ⟨M,hM⟩ := shortBound P A hA γ hγ d b hs.2 y K hd
    refine ⟨M,?_⟩
    filter_upwards [self_mem_nhdsWithin,hM] with r hr hm
    rw [hsame r hr] at hm
    exact hm
  -- Only the reference initial coordinate enters the homogeneous equation.
  have hzero (v : Coord m) : Wirtinger.dbar (Z b.val) u v = 0 := by
    let w (r : ℝ) := Wirtinger.dbar (Z r) u v
    have hw (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt w (D r (w r)) J r := by
      have h : HasDerivWithinAt w
          (Wirtinger.dz (F r) (Z r u) (w r) +
            Wirtinger.dbar (F r) (Z r u) (star (Wirtinger.dz (Z r) u (star v)))) J r :=
        (hvar u hu).2.1 r hr v
      rw [dzOfComplex (hF r hr),barOfComplex (hF r hr),add_zero,hZu r] at h
      exact h
    exact zeroAtEnd (L := D) (w := w) hab.le hw ((hvar u hu).1 v).2 hD
  have db : DifferentiableAt ℝ (Z b.val) u := by
    let G : ℝ × Coord m → Coord m := fun q => Z q.1 q.2
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G (J ×ˢ V) (b.val,u))
        (J ×ˢ V) (b.val,u) :=
      (hsm.differentiableOn (by simp) (b.val,u) ⟨hb,hu⟩).hasFDerivWithinAt
    exact (derivativeOnSlice hd hb (hV.mem_nhds hu)).differentiableAt
  have hlinear : ComplexAt (Z b.val) u := by
    refine ⟨db,?_⟩
    intro v
    have h := (barCriterion (Z b.val) u (star v)).mp (hzero (star v))
    simpa only [star_star] using h
  have hp : p.val ∈ K.total.source := by
    have h := (hdata u hu).1
    rwa [he] at h
  refine preservesByChart (p := p) (F := transport P A hA γ hγ a b)
    K V σ hp (hV.mem_nhds hu) ?_ ?_ ?_
  · intro z hz
    exact ⟨(hdata z hz).1,(hdata z hz).2.1⟩
  · intro z hz
    rw [transportEval]
    exact ((hdata z hz).2.2.2.2.2.2 b.val hb).1
  · apply complexCongr hlinear
    exact Eventually.of_forall fun z =>
      congrArg (fun x : X => (K.total x).2) (transportEval P A hA γ hγ a b (σ z))

end LiftLinearity

open LiftLinearity

/-- Propagation of complex linearity along a horizontal lift, the forward
variation step in Li–Sheng, Lemma 3.15. The coefficient conditions are
imposed solely at points of the lifted arc. The conclusion concerns the
real differential of the actual transport in every pair of adapted
endpoint coordinates. -/
theorem complexLinearTransportAlongLift
    (P : ComplexBundle n m Y f) (A : OneZeroConnection P) (hA : CompleteConnection A)
    (γ : ℝ → S) (hγ : SmoothBundlePath n γ) (x : FiberAt f (γ 0))
    (t : TransportTime)
    (hcover :
      let c := chosenHorizontalCurve P A hA γ hγ originTime x
      ∀ r ∈ Icc (0 : ℝ) t.val, ∃ K : AdaptedBundleChart P,
        c r ∈ K.total.source ∧
        ∀ s ∈ Icc (0 : ℝ) t.val, c s ∈ K.total.source → VanishingColumns A K (c s)) :
    ComplexLinearFiberDifferential P (transport P A hA γ hγ originTime t) x := by
  let T := transport P A hA γ hγ
  let c := chosenHorizontalCurve P A hA γ hγ originTime x
  let I := Icc (0 : ℝ) t.val
  have ht : 0 ≤ t.val := t.property.1
  have sub : I ⊆ timeInterval := fun _ hr => ⟨hr.1,hr.2.trans t.property.2⟩
  have cc : ContinuousOn c I := (curveContinuous P A hA γ hγ originTime x).mono sub
  have hstart : c 0 = x.val := by
    calc
      _ = (T originTime originTime x).val :=
        (transportEval P A hA γ hγ originTime originTime x).symm
      _ = x.val := congrArg Subtype.val (congrFun (transportId P A hA γ hγ originTime) x)
  have hx : ∃ K : AdaptedBundleChart P, x.val ∈ K.total.source := by
    obtain ⟨K,hK,_⟩ := hcover 0 ⟨le_rfl,ht⟩
    have h : c 0 ∈ K.total.source := hK
    rw [hstart] at h
    exact ⟨K,h⟩
  have hy : ∃ K : AdaptedBundleChart P, (T originTime t x).val ∈ K.total.source := by
    obtain ⟨K,hK,_⟩ := hcover t.val ⟨ht,le_rfl⟩
    refine ⟨K,?_⟩
    change (transport P A hA γ hγ originTime t x).val ∈ K.total.source
    rw [transportEval]
    exact hK
  refine differentialOfPreserves (P := P) (F := T originTime t) (p := x) ?_ hx hy
  let Q (r : ℝ) : Prop := ∀ hr : r ∈ timeInterval,
    Preserves P (T originTime ⟨r,hr⟩) x
  have h0 : Q 0 := by
    intro _
    change Preserves P (T originTime originTime) x
    have h : T originTime originTime = id := transportId P A hA γ hγ originTime
    rw [h]
    exact preservesId P x
  have hfinal : Q t.val := by
    apply LiftLinearity.intervalPropagation ht Q h0
    intro r hr
    obtain ⟨K,hK,hcoeff⟩ := hcover r hr
    have hc : Tendsto c (𝓝[I] r) (𝓝 (c r)) := cc r hr
    have hs : ∀ᶠ y in 𝓝 (c r), y ∈ K.total.source := K.total.open_source.mem_nhds hK
    have hm : ∀ᶠ s in 𝓝[I] r, c s ∈ K.total.source := hc.eventually hs
    obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhdsWithin_iff.mp hm
    refine ⟨δ,hδ,?_⟩
    intro a b ha hb hleft hright hab hQa hb'
    let α : TransportTime := ⟨a,sub ha⟩
    let β : TransportTime := ⟨b,hb'⟩
    let y := T originTime α x
    have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
    have same (s : ℝ) (hs' : s ∈ Icc a b) :
        chosenHorizontalCurve P A hA γ hγ α y s = c s :=
      restart P A hA γ hγ originTime α x s (sub (hsub hs'))
    have stay (s : ℝ) (hs' : s ∈ Icc a b) :
        chosenHorizontalCurve P A hA γ hγ α y s ∈ K.total.source := by
      rw [same s hs']
      have hball : s ∈ Metric.ball r δ := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        constructor
        · linarith [hs'.1]
        · linarith [hs'.2]
      exact hU ⟨hball,hsub hs'⟩
    have cols (s : ℝ) (hs' : s ∈ Icc a b) :
        VanishingColumns A K (chosenHorizontalCurve P A hA γ hγ α y s) := by
      have hk := stay s hs'
      rw [same s hs'] at hk ⊢
      exact hcoeff s (hsub hs') hk
    have hsegment : Preserves P (T α β) y :=
      onAdaptedArc P A hA γ hγ α β hab y K stay cols
    have hbefore : Preserves P (T originTime α) x := hQa (sub ha)
    have hcomp : T α β ∘ T originTime α = T originTime β :=
      transportComp P A hA γ hγ originTime α β
    change Preserves P (T originTime β) x
    rw [← hcomp]
    exact preservesComp hbefore hsegment
  exact hfinal t.property

end ComplexFiberBundle.Geometry.ParallelTransport
end
