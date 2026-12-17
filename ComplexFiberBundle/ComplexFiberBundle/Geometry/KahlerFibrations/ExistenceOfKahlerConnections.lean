import ComplexFiberBundle.Geometry.KahlerFibrations.LiftQuotientPurity
import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftComplexification
import ComplexFiberBundle.Geometry.KahlerFibrations.GluingMovingKahlerMatrices
import ComplexFiberBundle.Geometry.KahlerFibrations.ReferenceKillingDecomposition

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {o c : S} {U : CoordinateBall n c}


omit [T2Space S] in
/-- In a holomorphic base chart the real transition map commutes with i. -/
private theorem iBase (s t z : S) (hs : z ∈ (chartAt (Coord n) s).source)
    (ht : z ∈ (chartAt (Coord n) t).source) (u : Coord n) :
    let D := transitionD (chartAt (Coord n) s) (chartAt (Coord n) t) z
    D (Complex.I • u) = Complex.I • D u := by
  let e := chartAt (Coord n) s
  let g := chartAt (Coord n) t
  have ht' : e.symm (e z) ∈ g.source := by rw [e.left_inv hs]; exact ht
  have hi := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) s).mdifferentiableAt_symm
    (e.map_source hs)
  have ho := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) t).mdifferentiableAt ht'
  have hd : DifferentiableAt ℂ (fun p => g (e.symm p)) (e z) :=
    mdifferentiableAt_iff_differentiableAt.mp (ho.comp (e z) hi)
  dsimp only [transitionD]
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (fun p => g (e.symm p)) (e z)) Complex.I u

/-- The coefficient of the prescribed Dolbeault field relative to a
unitary trivialisation, read in all admissible real frame germs. -/
def CoefficientOf (P : ComplexBundle n m Y f) (M : FiberMetric P)
    (d : DbarCoefficients n m S Y) (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (B : Coeff f o U Y m) : Prop :=
  ∀ (a : U.coord.source) (u : Coord n) (x : FiberAt f o) (i j : S × Y),
    (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
    ∀ G, Frame M i j (P.chart j x.val).1 (familyChart P U e i j x) G
      (productPoint P a.val x i j) →
    coefficient P d i (familyChart P U e i j x) G
      (productPoint P a.val x i j) (ballVector U i.1 a u) = B a j x u

/-- The germ is given by the two genuine inverse charts and the chosen
trivialization. Neither of the arbitrary extensions of the charts is used. -/
theorem familyChart_coordinates
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (a : U.coord.source) (x : FiberAt f o) (i j : S × Y)
    (hi : (e (a,x)).val ∈ (P.chart i).source) (hj : x.val ∈ (P.chart j).source) :
    ∀ᶠ q in 𝓝 (productPoint P a.val x i j),
      ∃ b : U.coord.source, ∃ y : FiberAt f o,
        b.val = (chartAt (Coord n) i.1).symm q.1 ∧
        y.val = (P.chart j).symm ((P.chart j x.val).1,q.2) ∧
        familyChart P U e i j x q = P.chart i (e (b,y)).val := by
  let C := chartAt (Coord n) i.1
  let p := productPoint P a.val x i j
  have ha : a.val ∈ C.source := by
    have h := P.inBase i _ hi
    rw [hs.1 (a,x)] at h
    exact h
  have hc : C.symm p.1 ∈ U.coord.source := by
    change C.symm (C a.val) ∈ U.coord.source
    rw [C.left_inv ha]
    exact a.property
  have hb : ∀ᶠ q in 𝓝 p, C.symm q.1 ∈ U.coord.source :=
    ((C.symm.continuousAt (C.map_source ha)).comp (x := p) continuousAt_fst).eventually
      (U.coord.open_source.eventually_mem hc)
  have h₀ : ((P.chart j x.val).1,p.2) ∈ (P.chart j).target :=
    (P.chart j).map_source hj
  have hy : ∀ᶠ q in 𝓝 p, ((P.chart j x.val).1,q.2) ∈ (P.chart j).target :=
    (show ContinuousAt (fun q : TotalModel n m => ((P.chart j x.val).1,q.2)) p from
      continuousAt_const.prodMk_nhds continuousAt_snd).eventually
        ((P.chart j).open_target.eventually_mem h₀)
  filter_upwards [hb,hy] with q hq hq'
  refine ⟨baseParam U i.1 q.1,slice P x j q.2,?_,?_,rfl⟩
  · unfold baseParam
    rw [dite_eq_left hq]
  · obtain ⟨hsj,heq⟩ := sliceChart P x j hj q.2 hq'
    exact ((P.chart j).left_inv hsj).symm.trans (congrArg (P.chart j).symm heq)

/-- Both germs are over the base. In particular the vertical differential
has its genuine inverse even before any associated connection is known. -/
theorem Frame.verticalInverseBeforeLift {i j : S × Y} {s₀ : Coord n}
    {F G : TotalModel n m → TotalModel n m} {p : TotalModel n m}
    (h : Frame M i j s₀ F G p) (v : Coord m) :
    vmap G (F p) (vmap F p v) = v := by
  have hbase : ∀ᶠ z in 𝓝 (F p), (G z).1 = z.1 := h.over
  have hFbase : ∀ᶠ q in 𝓝 p, (F q).1 = q.1 := by
    filter_upwards [h.gf, h.smoothF.continuousAt.eventually hbase] with q hq hb
    exact hb.symm.trans (congrArg Prod.fst hq)
  let π := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  let L := ContinuousLinearMap.id ℝ (TotalModel n m)
  have hf : DifferentiableAt ℝ F p := h.smoothF.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (F p) := h.smoothG.differentiableAt (by simp)
  have he : G ∘ F =ᶠ[𝓝 p] ⇑L := h.gf
  have hd := (hg.hasFDerivAt.comp p hf.hasFDerivAt).unique
    (L.hasFDerivAt.congr_of_eventuallyEq he)
  have ho : ⇑π ∘ F =ᶠ[𝓝 p] ⇑π := hFbase
  have hπ := (π.hasFDerivAt.comp p hf.hasFDerivAt).unique
    (π.hasFDerivAt.congr_of_eventuallyEq ho)
  have hv := congrArg (fun D : TotalModel n m →L[ℝ] Coord n => D (0,v)) hπ
  have hvert : fderiv ℝ F p (0,v) = (0,vmap F p v) := Prod.ext hv rfl
  have h' := congrArg (fun D : TotalModel n m →L[ℝ] TotalModel n m => D (0,v)) hd
  change fderiv ℝ G (F p) (fderiv ℝ F p (0,v)) = (0,v) at h'
  rw [hvert] at h'
  exact congrArg Prod.snd h'

/-- In the adapted chart at e(a,x), the difference of the given operator
and the product operator is the vertical pushforward of B. This formula
uses only the given trivialization. There is no test over inverse germs. -/
def ProductDifference (P : ComplexBundle n m Y f) (d : DbarCoefficients n m S Y)
    (U : CoordinateBall n c)
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (B : Coeff f o U Y m) : Prop :=
  ∀ (a : U.coord.source) (x : FiberAt f o) (i j : S × Y),
    (e (a,x)).val ∈ (P.chart i).source → x.val ∈ (P.chart j).source →
    let F := familyChart P U e i j x
    let p : TotalModel n m := (chartAt (Coord n) i.1 a.val,(P.chart j x.val).2)
    let z := P.chart i (e (a,x)).val
    ∀ u : Coord n, let b := transitionD U.coord (chartAt (Coord n) i.1) a.val u
      d i z b - (2 : ℝ)⁻¹ • ((fderiv ℝ F p (b,0)).2 +
        P.J i z (fderiv ℝ F p (Complex.I • b,0)).2) = (fderiv ℝ F p (0,B a j x u)).2

/-- The previous reading in inverse frames and the direct, forward
coordinate formula are equivalent. The forward implication constructs an
inverse at every admissible point of every chart, by familyFrameAt. -/
theorem coefficientOf_iff_productDifference
    (e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source})
    (hs : SmoothBundleEquiv P U e)
    (T : ∀ a : U.coord.source, FiberAt f o ≃ FiberAt f a.val)
    (he : ∀ a x, (e (a,x)).val = (T a x).val) (hu : ∀ a, IsUnitary M (T a))
    {B : Coeff f o U Y m} :
    CoefficientOf P M d U e B ↔ ProductDifference P d U e B := by
  constructor
  · intro h a x i j hi hj F p z u b
    obtain ⟨hc,G,hG,_,_⟩ := familyFrameAt (M := M) e hs (fun a => ⇑(T a)) he hu
      a x i j hi hj
    have hz : F p = z := hc
    have hv : vmap G (F p) (d i (F p) b - trivial F p (P.J i (F p)) b) = B a j x u :=
      h a u x i j hi hj G hG
    change d i z b - trivial F p (P.J i z) b = vmap F p (B a j x u)
    rw [← hz,← hv]
    exact (hG.verticalRightInverse _).symm
  · intro h a u x i j hi hj G hG
    let F := familyChart P U e i j x
    let p := productPoint P a.val x i j
    have hc : F p = P.chart i (e (a,x)).val :=
      (familyFrameAt (M := M) e hs (fun a => ⇑(T a)) he hu a x i j hi hj).1
    have hv := h a x i j hi hj u
    let z := P.chart i (e (a,x)).val
    change d i z (ballVector U i.1 a u) - trivial F p (P.J i z) (ballVector U i.1 a u) =
      vmap F p (B a j x u) at hv
    change F p = z at hc
    rw [← hc] at hv
    change vmap G (F p) (d i (F p) (ballVector U i.1 a u) -
      trivial F p (P.J i (F p)) (ballVector U i.1 a u)) = B a j x u
    rw [hv]
    exact hG.verticalInverseBeforeLift _

/-- The local hypothesis involves the image of the complexified Lie
algebra, with no prescribed decomposition or direct sum condition. -/
def UnitaryPatch (M : FiberMetric P) (d : DbarCoefficients n m S Y)
    (o : S) (U : CoordinateBall n c) : Prop :=
  ∃ e : U.coord.source × FiberAt f o ≃ {x : X // f x ∈ U.coord.source},
    SmoothBundleEquiv P U e ∧
    (∃ T : ∀ a : U.coord.source, FiberAt f o ≃ FiberAt f a.val,
      (∀ a x, (e (a,x)).val = (T a x).val) ∧ ∀ a, IsUnitary M (T a)) ∧
    ∃ B : Coeff f o U Y m, SpanForm M U B ∧ ProductDifference P d U e B

/-- The local existence statement in the same moving frames used by `UnitaryRadialTransport`. -/
theorem UnitaryPatch.localConnection (h : UnitaryPatch M d o U) :
    Nonempty (Patch M d U.coord.source) := by
  obtain ⟨e,hs,⟨T,he,hu⟩,B,hB,hdiff⟩ := h
  have hcoeff := (coefficientOf_iff_productDifference e hs T he hu).mpr hdiff
  obtain ⟨V,hV,hk,hv⟩ := smoothReferenceDecomposition hB
  obtain ⟨H,hH,hchange⟩ := existsLocalRealLift (P := P) (M := M)
    e hs (fun a => ⇑(T a)) he hu d hV hk
      (fun a u x i j hi hj G hf => (hcoeff a u x i j hi hj G hf).trans (hv a u j x hj))
  obtain ⟨C,hC⟩ := existsLiftComplexification n m
  let K := fun i z => C (H i z)
  have hreal (i : S × Y) (b : Coord n) :
      applyReal (K i) b = fun z => H i z b := by
    funext z
    exact congrArg (fun L : Coord n →L[ℝ] TotalModel n m => L b) (hC (H i z)).1
  refine ⟨⟨K,?_,?_,?_,?_,?_⟩⟩
  · intro i x hx hs'
    exact C.contDiff.contDiffAt.comp _ (hH i x hs' hx).1
  · intro i x hx hs' b
    dsimp only [K]
    rw [(hC _).2]
    have hproj := (hH i x hs' hx).2.1
    simp only [map_neg,hproj]
  · intro i j x hi hj hs' b
    dsimp only [K]
    rw [(hC _).2,(hC _).2]
    have hI := iBase i.1 j.1 (f x) (P.inBase i _ hi) (P.inBase j _ hj) b
    dsimp only at hI
    rw [← hI,hchange i j x hs' hi hj b,hchange i j x hs' hi hj (Complex.I • b),
      map_neg]
  · intro i x hx hs' b
    dsimp only
    rw [hreal,hreal]
    exact (hH i x hs' hx).2.2.1 b
  · intro i x hx hs' b v w
    dsimp only
    rw [hreal]
    exact (hH i x hs' hx).2.2.2 b v w

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end


noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {M : FiberMetric P} {d : DbarCoefficients n m S Y}
  {o c : S} {U : CoordinateBall n c}


private def turn (n : ℕ) : Coord n →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u => Complex.I • u
       map_add' := fun _ _ => smul_add _ _ _
       map_smul' := fun r u => smul_comm Complex.I r u } : Coord n →ₗ[ℝ] Coord n)

def projected (P : ComplexBundle n m Y f) (V : Coeff f o U Y m) :
    Coeff f o U Y m :=
  fun a j x => (2 : ℝ)⁻¹ • (V a j x +
    (P.J j (P.chart j x.val)).comp ((V a j x).comp (turn n)))

lemma projected_apply (P : ComplexBundle n m Y f) (V : Coeff f o U Y m)
    (a : U.coord.source) (j : S × Y) (x : FiberAt f o) (u : Coord n) :
    projected P V a j x u =
      V a j x ((2 : ℝ)⁻¹ • u) +
        P.J j (P.chart j x.val) (V a j x ((2 : ℝ)⁻¹ • (Complex.I • u))) := by
  rw [map_smul (V a j x),map_smul (V a j x),map_smul,← smul_add]
  rfl

theorem projected_span (V : Coeff f o U Y m) (hV : SmoothReferenceLift P U V)
    (hk : ∀ a u, InfinitesimalUnitary M (fun j x => V a j x u)) :
    SpanForm M U (projected P V) := by
  constructor
  · intro Q _ _ s u z j x hs hu hj
    have hx : Plot P (fun _ : Q => x.val) z :=
      ⟨continuousAt_const,fun _ _ => contDiffAt_const⟩
    have h0 := hV Q s (fun _ => x) u z j hs hx hu hj
    have h1 := hV Q s (fun _ => x) (fun t => turn n (u t)) z j hs hx
      ((turn n).contDiff.contDiffAt.comp z hu) hj
    have h2 := (P.J j (P.chart j x.val)).contDiff.contDiffAt.comp z h1
    have hr : ContDiffAt ℝ ∞ (fun _ : Q => (2 : ℝ)⁻¹) z := contDiffAt_const
    exact hr.smul (h0.add h2)
  · intro a u j x hx
    let J := P.J j (P.chart j x.val)
    let L := V a j x
    change (2 : ℝ)⁻¹ • (L (Complex.I • u) + J (L (Complex.I • (Complex.I • u)))) =
      -J ((2 : ℝ)⁻¹ • (L u + J (L (Complex.I • u))))
    have hj : J (J (L (Complex.I • u))) = -L (Complex.I • u) :=
      P.square_J j _ ((P.chart j).map_source hx) _
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg,map_smul J,
      map_add J,hj,← smul_neg,neg_add_rev,neg_neg]
  · intro a u
    refine ⟨⟨_,hk a ((2 : ℝ)⁻¹ • u)⟩,⟨_,hk a ((2 : ℝ)⁻¹ • (Complex.I • u))⟩,?_⟩
    exact fun j y _ => projected_apply P V a j y u

/-- Complete radial transport supplies one fixed model fibre for the
entire connected base. Each coefficient belongs to the complex span. -/
theorem completePatches [ConnectedSpace S]
    {A : OneZeroConnection P} (ha : AssociatedKahler M d A) (h : CompleteConnection A)
    (o : S) : ∀ t : S, ∃ D : CoordinateBall n t, UnitaryPatch M d o D := by
  obtain ⟨balls,_,hballs⟩ := completeUnitaryAtlas ha h o
  intro t
  obtain ⟨e,hs,hT,V,hV,hk,hcoeff⟩ := hballs t
  refine ⟨balls t,e,hs,hT,projected P V,projected_span V hV hk,?_⟩
  obtain ⟨T,he,hu⟩ := hT
  apply (coefficientOf_iff_productDifference e hs T he hu).mp
  intro a u x i j hi hj G hf
  exact (hcoeff a u x i j hi hj G hf).trans (projected_apply P V a j x u).symm

/-- A covering unitary atlas with smooth coefficients taking values in
the complexification of the infinitesimal unitary fields. Trivialising
domains are expressed after refinement to coordinate balls. -/
def HasUnitaryAtlas (M : FiberMetric P) (d : DbarCoefficients n m S Y)
    (o : S) : Prop :=
  ∀ s : S, ∃ t : S, ∃ D : CoordinateBall n t,
    s ∈ D.coord.source ∧ UnitaryPatch M d o D

/-- Li–Sheng, Proposition 4.10. The Dolbeault input is recorded by its
vertical coefficients in the adapted charts. The atlas hypothesis includes
their anti-linear transformation relative to the product operator; no
integrability or a priori global inducing lift is required here.
The smooth manifold countability convention is used only to supply the
partition of unity. The reverse implication needs completeness. -/
theorem existenceOfKahlerConnections [ConnectedSpace S] [SigmaCompactSpace S]
    (M : FiberMetric P) (d : DbarCoefficients n m S Y) (o : S) :
    (HasUnitaryAtlas M d o → ∃ A : OneZeroConnection P, AssociatedKahler M d A) ∧
    (∀ A : OneZeroConnection P, AssociatedKahler M d A → CompleteConnection A →
      HasUnitaryAtlas M d o) := by
  classical
  constructor
  · intro ha
    let _ : IsManifold 𝓘(ℝ,Coord n) ∞ S :=
      NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold
        (E := Coord n) (X := S)
    unfold HasUnitaryAtlas at ha
    choose t D hD using ha
    let U := fun s => (D s).coord.source
    let H : ∀ s, Patch M d (U s) :=
      fun s => Classical.choice (hD s).2.localConnection
    exact associatedOfPatches U (fun s => (D s).coord.open_source)
      (fun s => ⟨s,(hD s).1⟩) H
  · intro A hA h s
    obtain ⟨D,hD⟩ := completePatches hA h o s
    exact ⟨s,D,D.center,hD⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
