import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.ParallelTransport.ComplexFrobeniusChart
import ComplexFiberBundle.Geometry.ParallelTransport.FlatFirstIntegral

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, Lemma 3.9, line 1265
(lem:flatness_local_trivialization).

The base and total coordinates in the conclusion are actual biholomorphic
charts into their complex model spaces. Their first-coordinate identity
expresses the projection condition. The equality Dc(σ v) = (Ds v,0)
expresses vanishing of every connection coefficient throughout the chart.

The forward implication uses the commuting-flow construction in
PaperGeometry.ComplexFrobeniusChart directly. Its inverse supplies the
fiber coordinates. The reverse implication differentiates their common
first-integral identities and uses symmetry of the second derivative.

This is the local normal form used in the nonlinear Riemann–Hilbert
correspondence of Theorem 3.21. Global transport still requires
completeness. The arbitrary curve-family geometry, moduli spaces and
nonabelian Hodge comparison for Theorem 1.16 (= 6.32) remain separate.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open Set Filter Topology
open scoped Manifold
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts

namespace NzLean.HolomorphicConnections.Lemma39

/-- The full manifold packaging from PaperGeometry.HolomorphicMonodromy.
This constructor records explicitly the scope of the manifold parameters
below. It applies to any finite-dimensional complex model and compatible
complex atlas on a Hausdorff second-countable space. -/
private def manifoldFromCharts (M E : Type)
    [n : NormedAddCommGroup E] [l : NormedSpace ℂ E]
    [d : FiniteDimensional ℂ E] [t : TopologicalSpace M]
    [c : ChartedSpace E M] [m : IsManifold 𝓘(ℂ,E) ⊤ M]
    [h : T2Space M] [q : SecondCountableTopology M] :
    ComplexManifold.{0} where
  carrier := M
  model := E
  normModel := n
  complexModel := l
  finiteModel := d
  topology := t
  charted := c
  smoothAtlas := m
  hausdorff := h
  countableBasis := q

/-- A holomorphic fiber bundle presented by trivializations over base
coordinate neighborhoods, with fixed complex fiber Y. The source of each
trivialization is the entire inverse image of its base neighborhood.
The fiber charts are ordinary charts of Y. These data are independent of
the connection. -/
structure BundleCoordinates (X B Y : ComplexManifold.{0})
    (f : X.carrier → B.carrier) where
  base : B.carrier → OpenPartialHomeomorph B.carrier B.model
  baseCenter : ∀ b, b ∈ (base b).source
  baseHol : ∀ b, (base b).MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model)
  fiber : Y.carrier → OpenPartialHomeomorph Y.carrier Y.model
  fiberCenter : ∀ z, z ∈ (fiber z).source
  fiberHol : ∀ z, (fiber z).MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
  bundleMap : B.carrier → OpenPartialHomeomorph X.carrier (B.carrier × Y.carrier)
  fullSource : ∀ b, (bundleMap b).source = f ⁻¹' (base b).source
  fullTarget : ∀ b, (bundleMap b).target =
    Set.prod (base b).source (Set.univ : Set Y.carrier)
  projects : ∀ b x, x ∈ (bundleMap b).source → (bundleMap b x).1 = f x
  bundleHol : ∀ b, (bundleMap b).MDifferentiable 𝓘(ℂ,X.model)
    (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))

namespace BundleCoordinates

variable {X B Y : ComplexManifold.{0}} {f : X.carrier → B.carrier}
  (C : BundleCoordinates X B Y f)

private theorem bundleCenter (x : X.carrier) :
    x ∈ (C.bundleMap (f x)).source := by
  rw [C.fullSource (f x)]
  exact C.baseCenter (f x)

private theorem productHol (b : B.carrier) (z : Y.carrier) :
    ((C.base b).prod (C.fiber z)).MDifferentiable
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) := by
  constructor
  · intro p hp
    change p.1 ∈ (C.base b).source ∧ p.2 ∈ (C.fiber z).source at hp
    have db : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
        𝓘(ℂ,B.model) ((C.base b) ∘ Prod.fst) p :=
      ((C.baseHol b).mdifferentiableAt hp.1).comp p mdifferentiableAt_fst
    have dz : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
        𝓘(ℂ,Y.model) ((C.fiber z) ∘ Prod.snd) p :=
      ((C.fiberHol z).mdifferentiableAt hp.2).comp p mdifferentiableAt_snd
    exact (db.prodMk dz).mdifferentiableWithinAt
  · intro p hp
    change p.1 ∈ (C.base b).target ∧ p.2 ∈ (C.fiber z).target at hp
    have db : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
        𝓘(ℂ,B.model) ((C.base b).symm ∘ Prod.fst) p :=
      ((C.baseHol b).mdifferentiableAt_symm hp.1).comp p mdifferentiableAt_fst
    have dz : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
        𝓘(ℂ,Y.model) ((C.fiber z).symm ∘ Prod.snd) p :=
      ((C.fiberHol z).mdifferentiableAt_symm hp.2).comp p mdifferentiableAt_snd
    exact (db.prodMk dz).mdifferentiableWithinAt

/-- The ordinary adapted coordinates obtained before straightening the
horizontal distribution. -/
def coord (i : X.carrier) : OpenPartialHomeomorph X.carrier (B.model × Y.model) :=
  (C.bundleMap (f i)).trans
    ((C.base (f i)).prod (C.fiber (C.bundleMap (f i) i).2))

theorem coordCenter (i : X.carrier) : i ∈ (C.coord i).source := by
  have hi := C.bundleCenter i
  have hr := (C.bundleMap (f i)).map_source hi
  rw [C.fullTarget (f i)] at hr
  exact ⟨hi,hr.1,C.fiberCenter _⟩

theorem coordHol (i : X.carrier) :
    (C.coord i).MDifferentiable 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) :=
  (C.bundleHol (f i)).trans (C.productHol (f i) (C.bundleMap (f i) i).2)

/-- The adapted coordinate neighborhoods cover the total space. -/
def cover : CoverDolbeault.OpenCover X.carrier X.carrier where
  U i := ⟨(C.coord i).source,(C.coord i).open_source⟩
  covers x := ⟨x,C.coordCenter x⟩

private theorem baseMem (i : X.carrier) (x : C.cover.U i) :
    f x.val ∈ (C.base (f i)).source := by
  have hx : x.val ∈ (C.coord i).source := x.property
  have h : x.val ∈ (C.bundleMap (f i)).source := hx.1
  rw [C.fullSource (f i)] at h
  exact h

/-- The actual adapted frames of the bundle. Their linear equivalences
are the derivatives of the chosen biholomorphic charts. -/
def frames : AdaptedFrames.Atlas (E := X.model) (B := B.model) f C.cover Y.model where
  chart := C.coord
  base := fun i => C.base (f i)
  source := fun _ => rfl
  inBase := C.baseMem
  adapted i x := by
    have hx : x.val ∈ (C.coord i).source := x.property
    exact congrArg (fun b => C.base (f i) b) (C.projects (f i) x.val hx.1)
  holomorphic x := by
    have hx := C.bundleCenter x
    have dp : MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,B.model)
        (Prod.fst ∘ (C.bundleMap (f x))) x :=
      mdifferentiableAt_fst.comp x ((C.bundleHol (f x)).mdifferentiableAt hx)
    have eq : f =ᶠ[𝓝 x] Prod.fst ∘ (C.bundleMap (f x)) := by
      filter_upwards [(C.bundleMap (f x)).open_source.mem_nhds hx] with y hy
      exact (C.projects (f x) y hy).symm
    exact dp.congr_of_eventuallyEq eq
  totalD i x := (C.coordHol i).mfderiv
    (show x.val ∈ (C.coord i).source from x.property)
  baseD i x := (C.baseHol (f i)).mfderiv (C.baseMem i x)
  total_derivative i x := ((C.coordHol i).mdifferentiableAt
    (show x.val ∈ (C.coord i).source from x.property)).hasMFDerivAt
  base_derivative i x :=
    ((C.baseHol (f i)).mdifferentiableAt (C.baseMem i x)).hasMFDerivAt

theorem inverseHol (i : X.carrier) (x : C.cover.U i) :
    MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
      (C.frames.chart i).symm (C.frames.chart i x.val) :=
  (C.coordHol i).mdifferentiableAt_symm
    ((C.coord i).map_source (show x.val ∈ (C.coord i).source from x.property))

end BundleCoordinates

section Translation

variable {E : Type} [NormedAddCommGroup E]

/-- Translation of base coordinates to the origin of the flow parameters. -/
private def baseShift (a : E) : OpenPartialHomeomorph E E :=
  let h : Homeomorph E E :=
    { toFun := fun q => a + q
      invFun := fun q => -a + q
      left_inv := by
        intro q
        change -a + (a + q) = q
        rw [← add_assoc, neg_add_cancel, zero_add]
      right_inv := by
        intro q
        change a + (-a + q) = q
        rw [← add_assoc, add_neg_cancel, zero_add]
      continuous_toFun := continuous_const.add continuous_id
      continuous_invFun := continuous_const.add continuous_id }
  h.toOpenPartialHomeomorph

variable [NormedSpace ℂ E]

private theorem baseShiftDeriv (a q : E) :
    HasFDerivAt (baseShift a) (ContinuousLinearMap.id ℂ E) q :=
  (ContinuousLinearMap.id ℂ E).hasFDerivAt.const_add a

private theorem baseShiftHol (a : E) :
    (baseShift a).MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) := by
  constructor
  · intro q _
    exact (baseShiftDeriv a q).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  · intro q _
    exact (baseShiftDeriv (-a) q).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt

private theorem baseShiftMFDeriv (a q : E) :
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (baseShift a) q : E →L[ℂ] E) =
      ContinuousLinearMap.id ℂ E := by
  rw [mfderiv_eq_fderiv]
  exact (baseShiftDeriv a q).fderiv

end Translation

/-- A common holomorphic first integral annihilates the bracket. The two
Hessian contributions agree by symmetry of the second derivative. -/
private theorem bracket_annihilated
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : E → W} {q : E} {A C : E → E}
    (hg : ContDiffAt ℂ 2 g q)
    (hA : DifferentiableAt ℂ A q) (hC : DifferentiableAt ℂ C q)
    (zA : ∀ᶠ r in 𝓝 q, fderiv ℂ g r (A r) = 0)
    (zC : ∀ᶠ r in 𝓝 q, fderiv ℂ g r (C r) = 0) :
    fderiv ℂ g q (VectorField.lieBracket ℂ A C q) = 0 := by
  have h₁ : ContDiffAt ℂ 1 (fderiv ℂ g) q := by
    apply hg.fderiv_right
    exact le_rfl
  have dg := h₁.differentiableAt (by simp)
  have differentiate (Y : E → E) (hY : DifferentiableAt ℂ Y q)
      (zY : ∀ᶠ r in 𝓝 q, fderiv ℂ g r (Y r) = 0) (w : E) :
      fderiv ℂ (fderiv ℂ g) q w (Y q) +
        fderiv ℂ g q (fderiv ℂ Y q w) = 0 := by
    have dc : HasFDerivAt (fun _ : E => (0 : W))
        (0 : E →L[ℂ] W) q := by
      apply hasFDerivAt_const
    have dz : HasFDerivAt (fun r => fderiv ℂ g r (Y r))
        (0 : E →L[ℂ] W) q := dc.congr_of_eventuallyEq zY
    have eval := congrArg (fun D : E →L[ℂ] W => D w)
      ((dg.hasFDerivAt.clm_apply hY.hasFDerivAt).unique dz)
    first
    | exact eval
    | rw [add_comm]
      exact eval
  have ac := differentiate C hC zC (A q)
  have ca := differentiate A hA zA (C q)
  have hs : fderiv ℂ (fderiv ℂ g) q (A q) (C q) =
      fderiv ℂ (fderiv ℂ g) q (C q) (A q) :=
    hg.isSymmSndFDerivAt (by simp) (A q) (C q)
  rw [hs] at ac
  change fderiv ℂ g q (fderiv ℂ C q (A q) - fderiv ℂ A q (C q)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (add_left_cancel (ac.trans ca.symm))

section AtlasCriterion

variable {X B : ComplexManifold.{0}} {V ι : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [SecondCountableTopology V]
  {f : X.carrier → B.carrier} {U : CoverDolbeault.OpenCover X.carrier ι}
  (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U V)
  (σ : k.HolomorphicLift)

/-- The complex Frobenius step in an actual adapted frame. The imported
commuting-flow theorem takes holomorphicity and the derivative commutation
identities proved below. In its construction composeFlows_fderiv_time
identifies the horizontal derivatives of the flow map Ψ. At the center
DΨ(u,v) = (u,F(p)u + v), an invertible linear map, so the holomorphic
inverse theorem produces the graph chart. We use its inverse directly. -/
private theorem coordinates_of_flat
    (inverseHol : ∀ i (x : U.U i),
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) 𝓘(ℂ,X.model)
        (k.chart i).symm (k.chart i x.val))
    (flat : FlatInAdaptedCharts k σ)
    (i : ι)
    (chartD : (k.chart i).MDifferentiable 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)))
    (baseD : (k.base i).MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model))
    (x : X.carrier) (hx : x ∈ (k.chart i).source) :
    ∃ s : OpenPartialHomeomorph B.carrier B.model,
      ∃ c : OpenPartialHomeomorph X.carrier (B.model × V),
        x ∈ c.source ∧
        s.MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) ∧
        c.MDifferentiable 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) ∧
        (∀ y ∈ c.source, f y ∈ s.source) ∧
        (∀ y ∈ c.source, (c y).1 = s (f y)) ∧
        ∀ y ∈ c.source, ∀ v : B.model,
          mfderiv 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) c y
            ((σ.val y).val v) =
              (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) s (f y) v,(0 : V)) := by
  classical
  letI : CompleteSpace B.model := FiniteDimensional.complete ℂ B.model
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let IX := 𝓘(ℂ,X.model)
  let IB := 𝓘(ℂ,B.model)
  let IP := 𝓘(ℂ,B.model).prod 𝓘(ℂ,V)
  let e := k.chart i
  let p := e x
  have eD : e.MDifferentiable IX IP := chartD
  have coverMem (y : X.carrier) (hy : y ∈ e.source) : y ∈ U.U i := by
    change y ∈ (U.U i : Set X.carrier)
    rw [← k.source i]
    exact hy
  let F := coordinateSlope k σ i
  let coords := (Module.finBasis ℂ B.model).equivFunL
  have hol : DifferentiableOn ℂ F e.target :=
    coordinateSlope_holomorphic k σ inverseHol i
  have fieldHol (j : Fin (Module.finrank ℂ B.model)) :
      DifferentiableOn ℂ (ComplexODE.horizontalField coords F j) e.target :=
    (differentiableOn_const _).prodMk (hol.clm_apply (differentiableOn_const _))
  have commute (j l : Fin (Module.finrank ℂ B.model))
      (q : B.model × V) (hq : q ∈ e.target) :
      fderiv ℂ (ComplexODE.horizontalField coords F l) q
          (ComplexODE.horizontalField coords F j q) =
        fderiv ℂ (ComplexODE.horizontalField coords F j) q
          (ComplexODE.horizontalField coords F l q) :=
    flat i q hq _ _
  obtain ⟨H⟩ := ComplexODE.exists_horizontalGraphChart coords F e.open_target
    (e.map_source hx) fieldHol commute
  have Hdiff (g : (B.model × V) → B.model × V) {q : B.model × V}
      (hg : DifferentiableAt ℂ g q) :
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,V))
        (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) g q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.mdifferentiableAt
  have HD : H.chart.MDifferentiable IP IP :=
    ⟨fun q hq => (Hdiff H.chart (H.forward q hq)).mdifferentiableWithinAt,
      fun q hq => (Hdiff H.chart.symm (H.backward q hq)).mdifferentiableWithinAt⟩
  let c := e.trans H.chart.symm
  have hc : x ∈ c.source := by
    refine ⟨hx, ?_⟩
    change p ∈ H.chart.target
    have fixed : H.chart (0,p.2) = p := H.fixes_center
    have mapped : H.chart (0,p.2) ∈ H.chart.target := H.chart.map_source H.center
    exact Eq.mp (congrArg (fun q : B.model × V => q ∈ H.chart.target) fixed) mapped
  have cD : c.MDifferentiable IX IP := eD.trans HD.symm
  let a := -p.1
  let s := (k.base i).trans (baseShift a)
  have sD : s.MDifferentiable IB IB := baseD.trans (baseShiftHol a)
  have baseMem (y : X.carrier) (hy : y ∈ c.source) : f y ∈ s.source :=
    ⟨k.inBase i ⟨y,coverMem y hy.1⟩, Set.mem_univ _⟩
  refine ⟨s,c,hc,sD,cD,baseMem,?_,?_⟩
  · intro y hy
    have ht : e y ∈ H.chart.target := hy.2
    have step := H.base (H.chart.symm (e y)) (H.chart.map_target ht)
    rw [H.chart.right_inv ht] at step
    have eq : (e y).1 = p.1 + (H.chart.symm (e y)).1 := step
    have proj : (e y).1 = k.base i (f y) :=
      k.adapted i ⟨y,coverMem y hy.1⟩
    change (H.chart.symm (e y)).1 = -p.1 + k.base i (f y)
    rw [← proj, eq, ← add_assoc, neg_add_cancel, zero_add]
  · intro y hy v
    let z : U.U i := ⟨y,coverMem y hy.1⟩
    let u := k.baseD i z v
    have baseValue : mfderiv IB IB s (f y) v = u := by
      have db : MDifferentiableAt IB IB (k.base i) (f y) :=
        (k.base_derivative i z).mdifferentiableAt
      have dt : MDifferentiableAt IB IB (baseShift a) (k.base i (f y)) :=
        (baseShiftHol a).mdifferentiableAt (baseMem y hy).2
      have db' : mfderiv IB IB (k.base i) (f y) =
          (k.baseD i z).toContinuousLinearMap := (k.base_derivative i z).mfderiv
      change mfderiv IB IB (baseShift a ∘ (k.base i)) (f y) v = u
      rw [mfderiv_comp (f y) dt db, db', baseShiftMFDeriv] <;> rfl
    rw [baseValue]
    have old := k.slopesFromLift_coordinates σ i z u
    change k.totalD i z ((σ.val y).val ((k.baseD i z).symm (k.baseD i z v))) = _ at old
    rw [ContinuousLinearEquiv.symm_apply_apply] at old
    have rhsVal : F (e y) = (k.slopesFromLift σ).slope i z := by
      have m := coverMem _ (e.map_target (e.map_source hy.1))
      have eq : F (e y) = (k.slopesFromLift σ).slope i ⟨e.symm (e y),m⟩ :=
        dite_eq_left m
      have mz : (⟨e.symm (e y),m⟩ : U.U i) = z := Subtype.ext (e.left_inv hy.1)
      exact eq.trans (congrArg ((k.slopesFromLift σ).slope i) mz)
    have cf : (mfderiv (𝓘(ℂ,B.model).prod 𝓘(ℂ,V))
        (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) H.chart.symm (e y) :
        (B.model × V) →L[ℂ] (B.model × V)) = fderiv ℂ H.chart.symm (e y) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] <;> rfl
    change mfderiv IX IP (H.chart.symm ∘ e) y ((σ.val y).val v) = (u,0)
    have d₁ : MDifferentiableAt IX IP e y := eD.mdifferentiableAt hy.1
    have d₂ : MDifferentiableAt IP IP H.chart.symm (e y) := HD.mdifferentiableAt_symm hy.2
    have de : mfderiv IX IP e y = (k.totalD i z).toContinuousLinearMap :=
      (k.total_derivative i z).mfderiv
    rw [mfderiv_comp y d₂ d₁, de, cf]
    change fderiv ℂ H.chart.symm (e y) (k.totalD i z ((σ.val y).val v)) = (u,0)
    rw [old]
    change fderiv ℂ H.chart.symm (e y) (u,(k.slopesFromLift σ).slope i z u) = (u,0)
    rw [← rhsVal]
    exact H.inverse_fderiv_horizontal hy.2 u

omit [SecondCountableTopology V] in
/-- Transfer the vanishing coefficients to an arbitrary original frame.
The second coordinate of the transition map annihilates every horizontal
field and consequently their bracket. The bracket is vertical, whereas
the kernel of the second-coordinate differential is the horizontal graph. -/
private theorem bracket_zero_of_chart
    (inverseHol : ∀ i (x : U.U i),
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) 𝓘(ℂ,X.model)
        (k.chart i).symm (k.chart i x.val))
    (i : ι)
    (chartD : (k.chart i).MDifferentiable 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)))
    (q : B.model × V) (hq : q ∈ (k.chart i).target)
    (s : OpenPartialHomeomorph B.carrier B.model)
    (c : OpenPartialHomeomorph X.carrier (B.model × V))
    (hc : (k.chart i).symm q ∈ c.source)
    (sD : s.MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model))
    (cD : c.MDifferentiable 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)))
    (hm : ∀ y ∈ c.source, f y ∈ s.source)
    (hz : ∀ y ∈ c.source, ∀ a : B.model,
      mfderiv 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) c y
        ((σ.val y).val a) =
          (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) s (f y) a,(0 : V)))
    (u v : B.model) :
    VectorField.lieBracket ℂ (coordinateHorizontal k σ i u)
      (coordinateHorizontal k σ i v) q = 0 := by
  classical
  let IX := 𝓘(ℂ,X.model)
  let IP := 𝓘(ℂ,B.model).prod 𝓘(ℂ,V)
  let e := k.chart i
  have coverMem (y : X.carrier) (hy : y ∈ e.source) : y ∈ U.U i := by
    change y ∈ (U.U i : Set X.carrier)
    rw [← k.source i]
    exact hy
  have eD : e.MDifferentiable IX IP := chartD
  let t := e.symm.trans c
  have tD : t.MDifferentiable IP IP := eD.symm.trans cD
  have ht : q ∈ t.source := ⟨hq,hc⟩
  let g : B.model × V → V := fun r => (t r).2
  have dg : DifferentiableOn ℂ g t.source := by
    intro r hr
    have mg : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) g r :=
      mdifferentiableAt_snd.comp r (tD.mdifferentiableAt hr)
    have mg' : MDifferentiableAt 𝓘(ℂ,B.model × V) 𝓘(ℂ,V) g r := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact mg
    exact mg'.differentiableAt.differentiableWithinAt
  have smooth : ContDiffAt ℂ 2 g q :=
    ((MultiComplexRegularity.differentiableOn_contDiffOn_complex t.open_source dg).of_le
      (by simp)).contDiffAt (t.open_source.mem_nhds ht)
  have sndD (r : B.model × V) (hr : r ∈ t.source) (w : B.model × V) :
      ((tD.mfderiv hr) w).2 = fderiv ℂ g r w := by
    have cf : (mfderiv (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) g r :
        (B.model × V) →L[ℂ] V) = fderiv ℂ g r := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      rfl
    rw [← cf]
    change _ = mfderiv IP 𝓘(ℂ,V) (Prod.snd ∘ t) r w
    rw [mfderiv_comp r mdifferentiableAt_snd (tD.mdifferentiableAt hr), mfderiv_snd]
    rfl
  -- The differential of the transition maps the entire horizontal
  -- graph onto the first factor, with an invertible change of base frame.
  have graph (r : B.model × V) (hr : r ∈ t.source) :
      ∃ b : B.model ≃L[ℂ] B.model, ∀ a : B.model,
        (tD.mfderiv hr) (coordinateHorizontal k σ i a r) = (b a,(0 : V)) := by
    let y := e.symm r
    have hy : y ∈ e.source := e.map_target hr.1
    have he : e y = r := e.right_inv hr.1
    let z : U.U i := ⟨y,coverMem y hy⟩
    let J : B.model ≃L[ℂ] B.model := sD.mfderiv (hm y hr.2)
    refine ⟨(k.baseD i z).symm.trans J, ?_⟩
    intro a
    let a₀ := (k.baseD i z).symm a
    have slope : coordinateSlope k σ i r = (k.slopesFromLift σ).slope i z :=
      dite_eq_left (coverMem y hy)
    have old : k.totalD i z ((σ.val y).val a₀) = coordinateHorizontal k σ i a r := by
      change _ = (a,coordinateSlope k σ i r a)
      rw [slope]
      exact k.slopesFromLift_coordinates σ i z a
    have same : t ∘ e =ᶠ[𝓝 y] c := by
      filter_upwards [e.open_source.mem_nhds hy] with x hx
      change c (e.symm (e x)) = c x
      rw [e.left_inv hx]
    have dt : MDifferentiableAt IP IP t (e y) := by
      rw [he]
      exact tD.mdifferentiableAt hr
    have de : mfderiv IX IP e y = (k.totalD i z).toContinuousLinearMap :=
      (k.total_derivative i z).mfderiv
    have chain : mfderiv IX IP (t ∘ e) y = mfderiv IX IP c y := by
      apply same.mfderiv_eq
    rw [mfderiv_comp y dt (eD.mdifferentiableAt hy), de] at chain
    have val := congrArg (fun D : X.model →L[ℂ] (B.model × V) =>
      D ((σ.val y).val a₀)) chain
    have res := val.trans (hz y hr.2 a₀)
    change mfderiv IP IP t (e y) (k.totalD i z ((σ.val y).val a₀)) =
      (J a₀,(0 : V)) at res
    rw [he, old] at res
    exact res
  have kills (a : B.model) :
      ∀ᶠ r in 𝓝 q, fderiv ℂ g r (coordinateHorizontal k σ i a r) = 0 := by
    filter_upwards [t.open_source.mem_nhds ht] with r hr
    obtain ⟨b,hb⟩ := graph r hr
    rw [← sndD r hr, hb a]
  have ds : DifferentiableAt ℂ (coordinateSlope k σ i) q :=
    (coordinateSlope_holomorphic k σ inverseHol i).differentiableAt
      (e.open_target.mem_nhds hq)
  have dH (a : B.model) : DifferentiableAt ℂ (coordinateHorizontal k σ i a) q :=
    (differentiableAt_const a).prodMk (ds.clm_apply (differentiableAt_const a))
  have fstH (a : B.model) (w : B.model × V) :
      (fderiv ℂ (coordinateHorizontal k σ i a) q w).1 = 0 := by
    have dc : HasFDerivAt (fun _ : B.model × V => a)
        (0 : (B.model × V) →L[ℂ] B.model) q := by
      apply hasFDerivAt_const
    exact congrArg (fun D : (B.model × V) →L[ℂ] B.model => D w)
      ((dH a).hasFDerivAt.fst.unique dc)
  let w := VectorField.lieBracket ℂ (coordinateHorizontal k σ i u)
    (coordinateHorizontal k σ i v) q
  have baseZero : w.1 = 0 := by
    change (fderiv ℂ (coordinateHorizontal k σ i v) q
        (coordinateHorizontal k σ i u q)).1 -
      (fderiv ℂ (coordinateHorizontal k σ i u) q
        (coordinateHorizontal k σ i v q)).1 = 0
    rw [fstH, fstH, sub_self]
  have labelZero : ((tD.mfderiv ht) w).2 = 0 := by
    rw [sndD q ht]
    exact bracket_annihilated smooth (dH u) (dH v) (kills u) (kills v)
  obtain ⟨b,hb⟩ := graph q ht
  let a := b.symm ((tD.mfderiv ht) w).1
  have hw : coordinateHorizontal k σ i a q = w := by
    apply (tD.mfderiv ht).injective
    rw [hb a]
    exact Prod.ext (b.apply_symm_apply _) labelZero.symm
  have ha : a = 0 := (congrArg Prod.fst hw).trans baseZero
  change w = 0
  rw [← hw, ha]
  simp [coordinateHorizontal]

end AtlasCriterion

/-- Li–Sheng, Lemma 3.9. A holomorphic connection on a holomorphic
fiber bundle over a connected complex base is flat exactly when every
point has adapted holomorphic coordinates with identically zero slopes.

HolomorphicLift is the project's holomorphic splitting of the tangent
projection. In PaperGeometry.WeilSlopeAtlas its coefficient realization
is given by slopesFromLift_coordinates, with horizontal fields of the
form H_u(q) = (u,A(q)u). The vertical bracket is the paper's curvature
DA(q)[H_u(q)]v - DA(q)[H_v(q)]u. The imported bracket equivalence
identifies its vanishing with FlatInAdaptedCharts.

Both coordinates s and c below are biholomorphic on their stated open
domains. Since Ds is invertible, the final identity expresses precisely
that the horizontal fields in these coordinates are (u,0) for every
base direction u. -/
theorem flat_iff_adapted_holomorphic_coordinates
    {X B Y : ComplexManifold.{0}} [ConnectedSpace B.carrier]
    {f : X.carrier → B.carrier}
    (C : BundleCoordinates X B Y f) (σ : C.frames.HolomorphicLift) :
    FlatInAdaptedCharts C.frames σ ↔
      ∀ x : X.carrier, ∃ s : OpenPartialHomeomorph B.carrier B.model,
        ∃ c : OpenPartialHomeomorph X.carrier (B.model × Y.model),
          x ∈ c.source ∧
          s.MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) ∧
          c.MDifferentiable 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) ∧
          (∀ y ∈ c.source, f y ∈ s.source) ∧
          (∀ y ∈ c.source, (c y).1 = s (f y)) ∧
          ∀ y ∈ c.source, ∀ v : B.model,
            mfderiv 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) c y
              ((σ.val y).val v) =
                (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) s (f y) v,(0 : Y.model)) := by
  letI : SecondCountableTopology Y.model := by
    let e := (Module.finBasis ℂ Y.model).equivFunL
    exact e.toHomeomorph.isInducing.secondCountableTopology
  constructor
  · intro flat x
    exact coordinates_of_flat C.frames σ C.inverseHol flat x (C.coordHol x)
      (C.baseHol (f x)) x (C.coordCenter x)
  · intro charts
    apply (flatInAdaptedCharts_iff_lieBracket_zero C.frames σ).mpr
    intro i q hq u v
    obtain ⟨s,c,hc,sD,cD,hm,_,hz⟩ := charts ((C.frames.chart i).symm q)
    exact bracket_zero_of_chart C.frames σ C.inverseHol i (C.coordHol i)
      q hq s c hc sD cD hm hz u v

end NzLean.HolomorphicConnections.Lemma39

end
