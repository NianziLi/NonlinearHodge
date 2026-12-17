import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.ReductionCurvatureType
import ComplexFiberBundle.Geometry.HiggsBundles.CompatibleConnectionProjection

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open private realCharts chartPlot plotCoordinates undoChart inChartsD inCharts chartForward chartBackward
  centerForward centerBackward modelCoordinates chainApply
  from ComplexFiberBundle.Geometry.HiggsBundles.CompatibleConnectionProjection
open private firstAxis reduced_smooth
  from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Coordinates

variable {E F B M N S : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace S] [ChartedSpace B S]

private theorem pushLie {f : E → F} {x : E} {V W : E → E} {V' W' : F → F}
    (hf : ContDiffAt ℝ ∞ f x) (hv : DifferentiableAt ℝ V x)
    (hw : DifferentiableAt ℝ W x) (hv' : DifferentiableAt ℝ V' (f x))
    (hw' : DifferentiableAt ℝ W' (f x))
    (rv : ∀ᶠ z in 𝓝 x, fderiv ℝ f z (V z) = V' (f z))
    (rw : ∀ᶠ z in 𝓝 x, fderiv ℝ f z (W z) = W' (f z)) :
    fderiv ℝ f x (VectorField.lieBracket ℝ V W x) = VectorField.lieBracket ℝ V' W' (f x) := by
  let d := fderiv ℝ f
  have dh : DifferentiableAt ℝ d x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have aux {A : E → E} {A' : F → F} (ha : DifferentiableAt ℝ A x)
      (hb : DifferentiableAt ℝ A' (f x)) (he : ∀ᶠ z in 𝓝 x, d z (A z) = A' (f z)) (u : E) :
      d x (fderiv ℝ A x u) + fderiv ℝ d x u (A x) = fderiv ℝ A' (f x) (d x u) := by
    have hl := dh.hasFDerivAt.clm_apply ha.hasFDerivAt
    have hr := hb.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] F => L u) (hl.unique (hr.congr_of_eventuallyEq he))
  have e : fderiv ℝ d x (V x) (W x) = fderiv ℝ d x (W x) (V x) :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have h1 := aux hw hw' rw (V x)
  have h2 := aux hv hv' rv (W x)
  rw [e] at h1
  change d x (fderiv ℝ W x (V x) - fderiv ℝ V x (W x)) =
    fderiv ℝ W' (f x) (V' (f x)) - fderiv ℝ V' (f x) (W' (f x))
  have hvx : d x (V x) = V' (f x) := rv.self_of_nhds
  have hwx : d x (W x) = W' (f x) := rw.self_of_nhds
  rw [map_sub, ← hvx, ← hwx, ← h1, ← h2, add_sub_add_right_eq_sub]

def fieldInChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (p : M) (V : M → E) (z : E) : E :=
  let e := chartAt E p
  tangentD ℝ E E e (e.symm z) (V (e.symm z))

def baseField (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Type} [TopologicalSpace S] [ChartedSpace B S] (s : S) (b : B) (t : S) : B :=
  let e := chartAt B s
  tangentD ℝ B B e.symm (e t) b

private theorem smoothField [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,B) ∞ S]
    {f : M → S} {p : M} {L : M → B → E} (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f p)
    (hl : SmoothLift E B f L) (b : B) :
    ContDiffAt ℝ ∞ (fieldInChart E p (fun z => L z (baseField B (f p) b (f z))))
      (chartAt E p p) := by
  let e := chartAt B (f p)
  let v := fun z => baseField B (f p) b (f z)
  have hplot : TangentPlot B E p (f ∘ id) v := by
    have h1 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (e ∘ f) p := (centerForward (f p)).comp p hf
    have h2 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (fun _ : M => b) p := contMDiffAt_const
    obtain ⟨c,hc,he⟩ := chartPlot (realCharts B S) (f p) h1 h2 rfl
    refine ⟨c, hc, ?_⟩
    have hm : ∀ᶠ z in 𝓝 p, f z ∈ e.source :=
      hf.continuousAt.tendsto (e.open_source.mem_nhds (mem_chart_source B (f p)))
    filter_upwards [he, hm] with z hz hm
    exact ⟨hz.1.trans (e.left_inv hm), hz.2⟩
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (id : M → M) p := contMDiffAt_id
  have hp := hl E M p id v hi hplot
  exact modelCoordinates (plotCoordinates (realCharts E M) hi hp)

private theorem undoTangent [IsManifold 𝓘(ℝ,E) ∞ M] (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) (u : E) :
    tangentD ℝ E E (chartAt E p).symm z
      (tangentD ℝ E E (chartAt E p) ((chartAt E p).symm z) u) = u := by
  have h := undoChart (realCharts E M) p _ ((chartAt E p).map_target hz) u
  rwa [(chartAt E p).right_inv hz] at h

private theorem relatedInCharts [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    {V : M → E} {U : N → F}
    (h : ∀ t, tangentD ℝ E F f t (V t) = U (f t)) (p : M) :
    let g := fun z => chartAt F (f p) (f ((chartAt E p).symm z))
    ∀ᶠ z in 𝓝 (chartAt E p p),
      fderiv ℝ g z (fieldInChart E p V z) = fieldInChart F (f p) U (g z) := by
  let a := chartAt E p
  let e := chartAt F (f p)
  let g := e ∘ f ∘ a.symm
  have htarget := a.map_source (mem_chart_source E p)
  have hc : ContinuousAt (f ∘ a.symm) (a p) :=
    (hf _).continuousAt.comp (a.symm.continuousAt htarget)
  have he : (f ∘ a.symm) (a p) ∈ e.source := by
    rw [Function.comp_apply, a.left_inv (mem_chart_source E p)]
    exact mem_chart_source F (f p)
  filter_upwards [a.open_target.mem_nhds htarget,
    hc.tendsto (e.open_source.mem_nhds he)] with z hz hez
  have da : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) a.symm z := (realCharts E M).2 _ _ hz
  have df := (hf (a.symm z)).mdifferentiableAt (by simp)
  have de : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) e (f (a.symm z)) :=
    (realCharts F N).1 _ _ hez
  have hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g z := de.comp z (df.comp z da)
  have hd : HasFDerivAt g (tangentD ℝ E F g z) z := inChartsD hg.hasMFDerivAt
  let u := fieldInChart E p V z
  have h1 : tangentD ℝ E F g z u =
      tangentD ℝ F F e (f (a.symm z)) (tangentD ℝ E F (f ∘ a.symm) z u) :=
    chainApply (df.comp z da) de u
  have h2 : tangentD ℝ E F (f ∘ a.symm) z u =
      tangentD ℝ E F f (a.symm z) (tangentD ℝ E E a.symm z u) := chainApply da df u
  have h3 : tangentD ℝ E E a.symm z u = V (a.symm z) := undoTangent p hz _
  change fderiv ℝ g z u =
    tangentD ℝ F F e (e.symm (e (f (a.symm z)))) (U (e.symm (e (f (a.symm z)))))
  change f (a.symm z) ∈ e.source at hez
  rw [hd.fderiv,h1,h2,h3,h,e.left_inv hez]

def chartBracket (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (p : M) (V W : M → E) : E :=
  VectorField.lieBracket ℝ (fieldInChart E p V) (fieldInChart E p W) (chartAt E p p)

private theorem relatedBracket [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    {V W : M → E} {V' W' : N → F}
    (hv : ContDiffAt ℝ ∞ (fieldInChart E p V) (chartAt E p p))
    (hw : ContDiffAt ℝ ∞ (fieldInChart E p W) (chartAt E p p))
    (hv' : ContDiffAt ℝ ∞ (fieldInChart F (f p) V') (chartAt F (f p) (f p)))
    (hw' : ContDiffAt ℝ ∞ (fieldInChart F (f p) W') (chartAt F (f p) (f p)))
    (rv : ∀ t, tangentD ℝ E F f t (V t) = V' (f t))
    (rw : ∀ t, tangentD ℝ E F f t (W t) = W' (f t)) :
    tangentD ℝ E F f p (chartBracket E p V W) = chartBracket F (f p) V' W' := by
  let a := chartAt E p
  let e := chartAt F (f p)
  let g := fun z => e (f (a.symm z))
  have hc : ContDiffAt ℝ ∞ g (a p) := (inCharts.mp (hf p)).2
  have hd : HasFDerivAt g (tangentD ℝ E F f p) (a p) :=
    inChartsD ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt
  have ha : g (a p) = e (f p) := by dsimp [g]; rw [a.left_inv (mem_chart_source E p)]
  have H := pushLie hc (hv.differentiableAt (by simp)) (hw.differentiableAt (by simp))
    (V' := fieldInChart F (f p) V') (W' := fieldInChart F (f p) W')
    (by rw [ha]; exact hv'.differentiableAt (by simp))
    (by rw [ha]; exact hw'.differentiableAt (by simp))
    (relatedInCharts hf rv p) (relatedInCharts hf rw p)
  rw [hd.fderiv,ha] at H
  exact H

private theorem baseField_self [IsManifold 𝓘(ℝ,B) ∞ S] (s : S) (b : B) :
    baseField B s b s = b := by
  have he := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,B)) (x := s)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at he
  exact congrArg (fun L : B →L[ℝ] B => L b) he

private theorem chartField_self [IsManifold 𝓘(ℝ,E) ∞ M] (p : M) (V : M → E) :
    fieldInChart E p V (chartAt E p p) = V p := by
  unfold fieldInChart
  dsimp only
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  exact congrArg (fun L : E →L[ℝ] E => L (V p))
    (mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := p))

private theorem baseConstant [IsManifold 𝓘(ℝ,B) ∞ S] (s : S) (b : B) :
    fieldInChart B s (baseField B s b) =ᶠ[𝓝 (chartAt B s s)] (fun _ => b) := by
  let e := chartAt B s
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source B s))] with z hz
  have ha : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e.symm z := (realCharts B S).2 _ _ hz
  have hb : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e (e.symm z) :=
    (realCharts B S).1 _ _ (e.map_target hz)
  have h : HasFDerivAt (fun x => e (e.symm x)) (tangentD ℝ B B (e ∘ e.symm) z) z :=
    inChartsD (hb.comp z ha).hasMFDerivAt
  have hid : HasFDerivAt (id : B → B) (tangentD ℝ B B (e ∘ e.symm) z) z := by
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact (e.right_inv hy).symm
  change tangentD ℝ B B e (e.symm z) (tangentD ℝ B B e.symm (e (e.symm z)) b) = b
  rw [e.right_inv hz, ← chainApply ha hb, show tangentD ℝ B B (e ∘ e.symm) z =
    ContinuousLinearMap.id ℝ B from hid.unique (ContinuousLinearMap.id ℝ B).hasFDerivAt]
  rfl

private theorem baseBracket [IsManifold 𝓘(ℝ,B) ∞ S] (s : S) (b c : B) :
    chartBracket B s (baseField B s b) (baseField B s c) = 0 := by
  unfold chartBracket VectorField.lieBracket
  rw [(baseConstant s b).fderiv_eq, (baseConstant s c).fderiv_eq]
  simp

end Coordinates

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local instance underlyingAtlas (Z : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,Z.model) ∞ Z.carrier := Submersion.underlyingRealManifold

def onReduction (AK : PrincipalConnection i.bundle) (r : R) (b : S.model) (t : R) : D :=
  AK.horizontal t (baseField S.model (i.bundle.proj r) b (i.bundle.proj t))

def onAssociated (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (x : X.carrier) (b : S.model) (z : X.carrier) : X.model :=
  (associatedFamily Q A z).val (baseField S.model (Q.f x) b (Q.f z))

theorem onReduction_horizontal (AK : PrincipalConnection i.bundle) (r : R) (b : S.model) :
    HorizontalGerm AK r b (fieldInChart D r (onReduction AK r b)) := by
  refine ⟨?_, smoothField (i.bundle.regularProj r) AK.smoothHorizontal b, ?_⟩
  · rw [chartField_self, onReduction, baseField_self]
  · let a := chartAt D r
    filter_upwards [a.open_target.mem_nhds (a.map_source (mem_chart_source D r))] with z hz
    change AK.form (a.symm z)
      (tangentD ℝ D D a.symm z
        (tangentD ℝ D D a (a.symm z) (onReduction AK r b (a.symm z)))) = 0
    rw [undoTangent r hz]
    exact AK.kills _ _

private theorem onReduction_vertical (AK : PrincipalConnection i.bundle) (r : R)
    (b c : S.model) :
    tangentD ℝ D S.model i.bundle.proj r
      (chartBracket D r (onReduction AK r b) (onReduction AK r c)) = 0 := by
  have hp (u : S.model) : ContDiffAt ℝ ∞
      (fieldInChart S.model (i.bundle.proj r) (baseField S.model (i.bundle.proj r) u))
      (chartAt S.model (i.bundle.proj r) (i.bundle.proj r)) :=
    contDiffAt_const.congr_of_eventuallyEq (baseConstant (i.bundle.proj r) u)
  exact (relatedBracket i.bundle.regularProj r
    (onReduction_horizontal AK r b).2.1 (onReduction_horizontal AK r c).2.1
    (hp b) (hp c) (fun t => AK.splits t _) (fun t => AK.splits t _)).trans
      (baseBracket (i.bundle.proj r) b c)

private theorem quotientSmooth
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (x : X.carrier) : ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,S.model) ∞ Q.f x := by
  obtain ⟨p, y, hp, _, he⟩ := Q.sections x
  have h := inCharts.mp (π.regularProj (p x))
  have hr : ContMDiffAt 𝓘(ℝ,P.model) 𝓘(ℝ,S.model) ∞ π.proj (p x) :=
    inCharts.mpr ⟨h.1, h.2.restrict_scalars ℝ⟩
  refine (hr.comp x hp).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact (congrArg Q.f hz.symm).trans (Q.over _ _)

def directBracket (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (x : X.carrier) (b c : S.model) : X.model :=
  chartBracket X.model x (onAssociated Q A x b) (onAssociated Q A x c)

variable [FiniteDimensional ℝ K]

theorem directBracket_eq (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (y : Y.carrier) (b c : S.model) :
    directBracket Q A (Q.q (i.inc r,y)) b c = quotientBracket Q A AK r y b c := by
  let g := fun t => reducedMap Q i (t,y)
  have hg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,X.model) ∞ g := by
    intro t
    have ha : ContMDiffAt 𝓘(ℝ,D) ((𝓘(ℝ,D)).prod (𝓘(ℝ,Y.model))) ∞
        (fun z : R => (z,y)) t := contMDiffAt_id.prodMk contMDiffAt_const
    have hm := (reduced_smooth Q i (t,y)).comp t ha
    exact hm
  have hd (t : R) (u : D) : tangentD ℝ D X.model g t u =
      productD ℝ D Y.model X.model (reducedMap Q i) t y (u,0) :=
    ((firstAxis ((reduced_smooth Q i (t,y)).mdifferentiableAt (by simp))).2 u).symm
  have hs (t : R) : Q.f (g t) = i.bundle.proj t := (Q.over (i.inc t) y).trans (i.over t)
  have hor (u : S.model) (t : R) : tangentD ℝ D X.model g t (onReduction AK r u t) =
      onAssociated Q A (g r) u (g t) := by
    rw [onReduction, hd, reductionLift Q A AK hA, onAssociated, hs r, hs t]
    rfl
  have hr (u : S.model) : ContDiffAt ℝ ∞
      (fieldInChart X.model (g r) (onAssociated Q A (g r) u)) (chartAt X.model (g r) (g r)) :=
    smoothField (quotientSmooth Q (g r)) (associated_smooth Q A) u
  have he := relatedBracket hg r (onReduction_horizontal AK r b).2.1
    (onReduction_horizontal AK r c).2.1 (hr b) (hr c) (hor b) (hor c)
  let w := chartBracket D r (onReduction AK r b) (onReduction AK r c)
  have hz : tangentD ℝ D S.model i.bundle.proj r w = 0 := onReduction_vertical AK r b c
  have hproj : verticalQuotient Q i A r y w = tangentD ℝ D X.model g r w := by
    rw [verticalQuotient, hz, hd]
    change _ - (show X.model from (associatedFamily Q A (Q.q (i.inc r,y))).val 0) = _
    rw [map_zero]
    exact sub_zero _
  refine he.symm.trans (hproj.symm.trans ?_)
  have h1 := verticalBracket_eq Q A AK hA r y
    (onReduction_horizontal AK r b) (onReduction_horizontal AK r c)
  have h2 := verticalBracket_eq Q A AK hA r y
    (Classical.choose_spec (exists_horizontalGerm AK r b))
    (Classical.choose_spec (exists_horizontalGerm AK r c))
  exact h1.trans h2.symm

theorem directCurvature20 (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (y : Y.carrier) (b c : S.model) :
    component20 (S := S) (Y := X) (directBracket Q A (Q.q (i.inc r,y))) b c = 0 := by
  have h := funext fun u => funext fun v => directBracket_eq Q A AK hA r y u v
  rw [h]
  exact quotientCurvature20 Q A AK hA r b c y

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
