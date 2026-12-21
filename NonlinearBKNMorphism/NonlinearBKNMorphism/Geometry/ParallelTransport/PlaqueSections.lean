import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueDifferential

/-! # Holomorphic horizontal sections on simply connected domains -/

noncomputable section
open Set Filter Topology
open scoped Manifold unitInterval Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Z A : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)

/-- A horizontal lift of a continuous path with a fixed starting point. -/
structure PathLift (γ : C(I,B.carrier)) (x : X.carrier) where
  curve : C(I,X.carrier)
  horizontal : P.Horizontal curve
  projects : f ∘ curve = γ
  start : curve 0 = x

/-- Existence of horizontal continuation along a specified class of paths. -/
def HasPathLifts : Prop :=
  ∀ (γ : C(I,B.carrier)) (x : X.carrier), f x = γ 0 → Nonempty (P.PathLift γ x)

/-- A horizontal map locally follows the plaque through its current value. -/
theorem horizontal_germ {T : Type*} [TopologicalSpace T] {c : T → X.carrier} (hc : Continuous c)
    (h : P.Horizontal c) (a : T) (i : X.carrier) (ha : c a ∈ (P.chart i).source) :
    c =ᶠ[𝓝 a] P.decode i (c a) ∘ f ∘ c := by
  let e := P.chart i
  filter_upwards [hc.continuousAt (e.open_source.mem_nhds ha), h i a ha] with b hb hq
  have he : e (c b) = (f (c b),(e (c a)).2) := Prod.ext (P.projects i _ hb) hq
  change c b = e.symm (f (c b),(e (c a)).2)
  rw [← he,e.left_inv hb]

/-- A map obtained by continuous horizontal continuation of a holomorphic
base map is holomorphic and has the prescribed horizontal derivative. -/
theorem hasMFDerivAt_horizontal
    (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
    (hs : P.HorizontalFor split) {c : A.carrier → X.carrier} (hc : Continuous c)
    (h : P.Horizontal c) (a : A.carrier) {j : A.carrier → B.carrier} (eq : f ∘ c = j)
    (dj : MDifferentiableAt 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a) :
    ∃ L : A.model →L[ℂ] X.model, HasMFDerivAt 𝓘(ℂ,A.model) 𝓘(ℂ,X.model) c a L ∧
      ∀ v, L v = (split (c a)).val (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v) := by
  let i := c a
  let e := P.chart i
  let d := P.decode i (c a)
  have hqa : j a = f (c a) := (congr_fun eq a).symm
  have ht : (j a,(e (c a)).2) ∈ e.target := by
    rw [hqa, ← P.projects i _ (P.center (c a))]
    exact e.map_source (P.center (c a))
  have dd : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (j a) :=
    (P.inverse i _ ht).comp (j a) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hl := P.horizontal_germ hc h a i (P.center (c a))
  rw [eq] at hl
  have hd := dd.hasMFDerivAt.comp a dj.hasMFDerivAt
  refine ⟨_,hd.congr_of_eventuallyEq hl,fun v => ?_⟩
  change mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (j a)
    (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v) = _
  have he := hs i (j a) (e (c a)).2 ht (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v)
  change mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (j a)
    (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v) =
      (split (d (j a))).val (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v) at he
  have hd' : d (j a) = c a := by
    change P.decode i (c a) (j a) = _
    rw [hqa, P.decode_self (P.center (c a))]
  exact he.trans (congrArg (fun y : X.carrier =>
    ((split y).val (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) j a v) : X.model)) hd')

/-- Horizontal continuation gives a unique section over a simply connected
domain whenever the paths used for continuation there admit lifts. -/
theorem existsUnique_horizontal_lift {T : Type*} [TopologicalSpace T]
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] (compat : P.Compatible)
    (j : C(T,B.carrier)) (a : T) (x : X.carrier) (hx : f x = j a)
    (complete : ∀ γ : C(I,T), γ 0 = a → Nonempty (P.PathLift (j.comp γ) x)) :
    ∃! g : C(T,X.carrier), g a = x ∧ f ∘ g = j ∧ P.Horizontal g := by
  letI := P.plaqueTopology
  let p := f ∘ (PlaquePoint.val : PlaquePoint X → X.carrier)
  let x' : PlaquePoint X := ⟨x⟩
  have ex (γ : C(I,T)) (hγ : γ 0 = a) :
      ∃ L : C(I,PlaquePoint X), L 0 = x' ∧ p ∘ L = j.comp γ := by
    obtain ⟨c⟩ := complete γ hγ
    refine ⟨⟨fun t => ⟨c.curve t⟩,P.continuous_of_horizontal c.curve.continuous c.horizontal⟩,
      congrArg PlaquePoint.mk c.start, c.projects⟩
  obtain ⟨G,⟨G0,GP⟩,unique⟩ := (P.plaque_localHomeomorph compat).existsUnique_continuousMap_lifts
    j a x' hx ex (by
      intro γ γ' Γ Γ' γ0 γ'0 Γ0 Γ'0 Γp Γ'p eq
      let g : Path a (γ 1) := ⟨γ,γ0,rfl⟩
      let g' : Path a (γ 1) := ⟨γ',γ'0,eq.symm⟩
      obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic g g'
      have H0 (r : I) : H (r,0) = a := H.eq_fst _ (Or.inl rfl) |>.trans γ0
      let K (r : I) : C(I,T) := H.toContinuousMap.comp
        ⟨fun s => (r,s),continuous_const.prodMk continuous_id⟩
      have lifting (r : I) : Nonempty (P.PathLift (j.comp (K r)) x) := complete _ (H0 r)
      let L (r : I) := (lifting r).some
      let J : (j.comp γ).HomotopyRel (j.comp γ') {0,1} := H.compContinuousMap j
      have vertices := P.horizontal_monodromy compat J (fun r => (L r).curve)
        (fun r => (L r).horizontal) (fun r s => congr_fun (L r).projects s)
        (fun r => (L r).start.trans (L 0).start.symm) 1
      let v : C(I,X.carrier) := ⟨_,P.plaque_to_original_continuous.comp Γ.continuous⟩
      let v' : C(I,X.carrier) := ⟨_,P.plaque_to_original_continuous.comp Γ'.continuous⟩
      have hL0 : v.toFun = (L 0).curve.toFun := by
        refine P.horizontal_eq_of_same_start compat v.continuous (L 0).curve.continuous
          (P.horizontal_of_continuous compat (by simpa [v] using Γ.continuous)) (L 0).horizontal ?_ 0 ?_
        · funext s
          exact (congr_fun Γp s).trans ((congr_fun (L 0).projects s).trans (J.apply_zero s)).symm
        · exact (congrArg PlaquePoint.val Γ0).trans (L 0).start.symm
      have hL1 : v'.toFun = (L 1).curve.toFun := by
        refine P.horizontal_eq_of_same_start compat v'.continuous (L 1).curve.continuous
          (P.horizontal_of_continuous compat (by simpa [v'] using Γ'.continuous)) (L 1).horizontal ?_ 0 ?_
        · funext s
          exact (congr_fun Γ'p s).trans ((congr_fun (L 1).projects s).trans (J.apply_one s)).symm
        · exact (congrArg PlaquePoint.val Γ'0).trans (L 1).start.symm
      have he := (congr_fun hL0 1).trans (vertices.symm.trans (congr_fun hL1 1).symm)
      exact congrArg PlaquePoint.mk he)
  let g : C(T,X.carrier) := ⟨_,P.plaque_to_original_continuous.comp G.continuous⟩
  have cg : @Continuous T (PlaquePoint X) _ P.plaqueTopology (fun t => ⟨g t⟩) := G.continuous
  refine ⟨g,⟨congrArg PlaquePoint.val G0,GP,P.horizontal_of_continuous compat cg⟩,?_⟩
  rintro h ⟨hh,hp,hr⟩
  let h' : C(T,PlaquePoint X) := ⟨_,P.continuous_of_horizontal h.continuous hr⟩
  have he := unique h' ⟨congrArg PlaquePoint.mk hh,hp⟩
  exact DFunLike.ext _ _ fun t => congrArg PlaquePoint.val (DFunLike.congr_fun he t)

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
