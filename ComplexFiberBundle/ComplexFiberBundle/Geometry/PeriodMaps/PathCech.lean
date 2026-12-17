import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHorizontalAtlases
import ComplexFiberBundle.Cohomology.KodairaSpencer.KernelCocycleClasses

/-! Compare the singular cycles used for rank-one monodromy with the
unrestricted-function resolution for the locally constant sheaf. Local
potentials have increments equal to transport along each small path. -/

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]


/-- Germs of locally constant functions, with no topology imposed on A. -/
def localCoeff (X A : Type) [TopologicalSpace X] [AddCommGroup A] : Cech.Coeff X A :=
  fun x =>
    { carrier := {u | ∃ c : A, ∀ᶠ y in 𝓝 x, u y = c}
      zero_mem' := ⟨0,Eventually.of_forall (fun _ => rfl)⟩
      add_mem' := by
        rintro u v ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b,(ha.and hb).mono fun _ h => congrArg₂ (· + ·) h.1 h.2⟩
      neg_mem' := by
        rintro u ⟨a,ha⟩
        exact ⟨-a,ha.mono fun _ h => congrArg Neg.neg h⟩ }

abbrev Rep (X A : Type) [TopologicalSpace X] [AddCommGroup A] := Code (localCoeff X A) ⊤
abbrev One (X A : Type) [TopologicalSpace X] [AddCommGroup A] := HOne (localCoeff X A) ⊤

def Tracks (a : Rep X A) (F : PathQuotient X →+ A) : Prop :=
  ∀ i, ∃ U : Set X, IsOpen U ∧ i ∈ U ∧
    ∀ p : C(I,X), (∀ t, p t ∈ U) → F (pathClass p) = a.rep i (p 1) - a.rep i (p 0)

theorem open_cover (a : Rep X A) :
    ∃ U : X → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, i ∈ U i) ∧
      ∀ i x, x ∈ U i → a.rep x - a.rep i ∈ localCoeff X A x := by
  have h (i : X) : ∀ᶠ x in 𝓝 i, a.rep x - a.rep i ∈ localCoeff X A x := by
    obtain ⟨b,hb⟩ := a.lift i trivial
    obtain ⟨c,hc⟩ := hb.self_of_nhds
    filter_upwards [hb,hc.eventually_nhds] with x hx hx'
    rw [show a.rep x - a.rep i = (a.rep x - b) - (a.rep i - b) by abel]
    exact (localCoeff X A x).sub_mem hx ⟨c,hx'⟩
  choose U hU ho hi using fun i => mem_nhds_iff.mp (h i)
  exact ⟨U,ho,hi,fun i _ hx => hU i hx⟩

theorem overlap {a : Rep X A} {i j x : X}
    (hi : a.rep x - a.rep i ∈ localCoeff X A x)
    (hj : a.rep x - a.rep j ∈ localCoeff X A x) :
    ∀ᶠ y in 𝓝 x, a.rep i y - a.rep j y = a.rep i x - a.rep j x := by
  have h := (localCoeff X A x).sub_mem hj hi
  rw [show a.rep x - a.rep j - (a.rep x - a.rep i) = a.rep i - a.rep j by abel] at h
  obtain ⟨c,hc⟩ := h
  exact hc.mono fun _ e => e.trans hc.self_of_nhds.symm

theorem exists_tracks (a : Rep X A) : ∃ F, Tracks a F := by
  obtain ⟨U,ho,hi,h⟩ := open_cover a
  have hc : CompatiblePotentials U a.rep := by
    intro i j x hx hy
    filter_upwards [overlap (a := a) (h i x hx) (h j x hy)] with y e
    calc
      _ = (a.rep i y - a.rep j y) - (a.rep i x - a.rep j x) +
            (a.rep j y - a.rep j x) := by abel
      _ = _ := by rw [e,sub_self,zero_add]
  obtain ⟨F,hF⟩ := exists_descendPotentials U ho (fun x => ⟨x,hi x⟩) a.rep hc
  exact ⟨F,fun i => ⟨U i,ho i,hi i,hF i⟩⟩

/-- Integrating the given path cocycle in contractible neighborhoods
produces the locally constant transition functions. -/
theorem exists_rep (hl : HasLocalContractions X) (F : PathQuotient X →+ A) :
    ∃ a : Rep X A, Tracks a F := by
  obtain ⟨U,w,h,hw⟩ := localFrames hl
  let a : Rep X A := {
    rep i y := F (w i y)
    lift i _ := by
      refine ⟨fun y => F (w i y),?_⟩
      filter_upwards [(h i).1.mem_nhds (h i).2.1] with x hx
      refine ⟨F (w x x - w i x),?_⟩
      filter_upwards [hw x i x (h x).2.1 hx] with y hy
      exact (map_sub F _ _).symm.trans (congrArg F hy) }
  refine ⟨a,fun i => ⟨U i,(h i).1,(h i).2.1,?_⟩⟩
  intro p hp
  rw [(h i).2.2 p hp,map_sub]

variable {a b : Rep X A} {F G : PathQuotient X →+ A}

theorem Tracks.equal_cycles (ha : Tracks a F) (hb : Tracks b G)
    (e : clQ a = clQ b) (z : IntegralH1 X) : F z.val = G z.val := by
  obtain ⟨u,hu⟩ := (eq_classes a b).mp e
  apply eq_on_integralH1 F G u _ z
  intro p
  have h : (G-F) (pathClass p) = u (p 1) - u (p 0) := by
    refine endpoint_formula_of_local _ _ ?_ p
    intro x
    obtain ⟨U,hU,hx,hf⟩ := ha x
    obtain ⟨V,hV,hy,hg⟩ := hb x
    obtain ⟨c,hc⟩ := hu x trivial
    obtain ⟨W,hW,ho,hz⟩ := mem_nhds_iff.mp hc
    refine ⟨W ∩ (U ∩ V),ho.inter (hU.inter hV),⟨hz,hx,hy⟩,?_⟩
    intro q hq
    rw [AddMonoidHom.sub_apply,hg q (fun t => (hq t).2.2),hf q (fun t => (hq t).2.1)]
    have ec : b.rep x (q 1) - a.rep x (q 1) - u (q 1) =
              b.rep x (q 0) - a.rep x (q 0) - u (q 0) :=
      (hW (hq 1).1).trans (hW (hq 0).1).symm
    calc
      _ = (b.rep x (q 1) - a.rep x (q 1) - u (q 1)) -
            (b.rep x (q 0) - a.rep x (q 0) - u (q 0)) + (u (q 1) - u (q 0)) := by abel
      _ = _ := by rw [ec,sub_self,zero_add]
  rw [AddMonoidHom.sub_apply] at h
  calc
    _ = G (pathClass p) - (G (pathClass p) - F (pathClass p)) := by abel
    _ = _ := by rw [h]; abel

theorem Tracks.equal_classes (hl : HasLocalContractions X) (d : Anchors X)
    (ha : Tracks a F) (hb : Tracks b G) (e : ∀ z : IntegralH1 X, F z.val = G z.val) :
    clQ a = clQ b := by
  let u : X → A := fun y => G (d.u y) - F (d.u y)
  refine (eq_classes a b).mpr ⟨u,fun x _ => ?_⟩
  obtain ⟨U,hU,hx,hf⟩ := ha x
  obtain ⟨V,hV,hy,hg⟩ := hb x
  obtain ⟨W,hW,hz,H,h0,h1,hH⟩ := hl x (U ∩ V) (hU.inter hV) ⟨hx,hy⟩
  refine ⟨b.rep x x - a.rep x x - u x,?_⟩
  filter_upwards [hW.mem_nhds hz] with y hy'
  let t : W := ⟨y,hy'⟩
  let p : C(I,X) := ⟨fun s => H (s,t),by fun_prop⟩
  have ep : p 0 = x := h0 t
  have eq : p 1 = y := h1 t
  have h : F (d.correct (pathClass p)) = G (d.correct (pathClass p)) :=
    e (d.retract (pathClass p))
  rw [d.correct_path,map_sub,map_sub,map_sub,map_sub,
    hf p (fun s => (hH s t).1),hg p (fun s => (hH s t).2),ep,eq] at h
  change b.rep x y - a.rep x y - (G (d.u y) - F (d.u y)) =
      b.rep x x - a.rep x x - (G (d.u x) - F (d.u x))
  calc
    _ = b.rep x x - a.rep x x - (G (d.u x) - F (d.u x)) +
      (b.rep x y - b.rep x x - (G (d.u y) - G (d.u x))) -
      (a.rep x y - a.rep x x - (F (d.u y) - F (d.u x))) := by abel
    _ = _ := by rw [h]; abel

/-- Evaluation of the local potentials on singular cycles. -/
def cycles (a : Rep X A) : IntegralH1 X →+ A :=
  (exists_tracks a).choose.comp (endpointBoundary X).ker.subtype

theorem Tracks.cycles_eq (ha : Tracks a F) (z : IntegralH1 X) : cycles a z = F z.val :=
  Tracks.equal_cycles (exists_tracks a).choose_spec ha rfl z

def evaluate (X A : Type) [TopologicalSpace X] [AddCommGroup A] :
    One X A → (IntegralH1 X →+ A) :=
  Quot.lift cycles (by
    intro p q h
    exact AddMonoidHom.ext (Tracks.equal_cycles (exists_tracks p).choose_spec
      (exists_tracks q).choose_spec (Quot.sound h)))

theorem evaluate_apply (a : Rep X A) (z : IntegralH1 X) :
    evaluate X A (clQ a) z = cycles a z := rfl

theorem evaluate_bijective [ConnectedSpace X] (hl : HasLocalContractions X) :
    Function.Bijective (evaluate X A) := by
  obtain ⟨d⟩ := anchors hl
  constructor
  · intro p q
    refine Quot.inductionOn p ?_
    intro a
    refine Quot.inductionOn q ?_
    intro b e
    exact Tracks.equal_classes hl d (exists_tracks a).choose_spec (exists_tracks b).choose_spec
      (DFunLike.congr_fun e)
  · intro v
    obtain ⟨a,ha⟩ := exists_rep hl (v.comp d.retract)
    exact ⟨clQ a,AddMonoidHom.ext fun z => (ha.cycles_eq z).trans (congrArg v (d.fixed z))⟩

/-- The singular and Čech realizations of the first cohomology group. -/
def comparison [ConnectedSpace X] (hl : HasLocalContractions X) (A : Type)
    [AddCommGroup A] : (IntegralH1 X →+ A) ≃ One X A :=
  (Equiv.ofBijective _ (evaluate_bijective hl)).symm

theorem comparison_eq [ConnectedSpace X] (hl : HasLocalContractions X)
    (v : IntegralH1 X →+ A) (a : Rep X A) :
    comparison hl A v = clQ a ↔ ∀ z, v z = cycles a z := by
  rw [← Equiv.eq_symm_apply]
  exact ⟨fun h => DFunLike.congr_fun h,fun h => AddMonoidHom.ext h⟩

theorem Tracks.add (ha : Tracks a F) (hb : Tracks b G)
    (c : Rep X A) (hc : ∀ x y, c.rep x y = a.rep x y + b.rep x y) :
    Tracks c (F + G) := by
  intro i
  obtain ⟨U,hU,hx,hf⟩ := ha i
  obtain ⟨V,hV,hy,hg⟩ := hb i
  refine ⟨U ∩ V,hU.inter hV,⟨hx,hy⟩,?_⟩
  intro p hp
  rw [AddMonoidHom.add_apply,hf p (fun s => (hp s).1),hg p (fun s => (hp s).2),hc,hc]
  abel

theorem cycles_add (a b c : Rep X A) (hc : ∀ x y, c.rep x y = a.rep x y + b.rep x y)
    (z : IntegralH1 X) : cycles c z = cycles a z + cycles b z :=
  ((exists_tracks a).choose_spec.add (exists_tracks b).choose_spec c hc).cycles_eq z

theorem Tracks.map (ha : Tracks a F) (m : A →+ B) (c : Rep X B)
    (hc : ∀ x y, c.rep x y = m (a.rep x y)) : Tracks c (m.comp F) := by
  intro i
  obtain ⟨U,hU,hx,hf⟩ := ha i
  refine ⟨U,hU,hx,?_⟩
  intro p hp
  rw [AddMonoidHom.comp_apply,hf p hp,hc,hc,map_sub]

theorem cycles_map (a : Rep X A) (m : A →+ B) (c : Rep X B)
    (hc : ∀ x y, c.rep x y = m (a.rep x y)) (z : IntegralH1 X) :
    cycles c z = m (cycles a z) :=
  ((exists_tracks a).choose_spec.map m c hc).cycles_eq z

theorem Tracks.pull (ha : Tracks a F) (f : C(Y,X)) (c : Rep Y A)
    (hc : ∀ x y, c.rep x y = a.rep (f x) (f y)) : Tracks c (F.comp (chains f)) := by
  intro i
  obtain ⟨U,hU,hx,hf⟩ := ha (f i)
  refine ⟨f ⁻¹' U,hU.preimage f.continuous,hx,?_⟩
  intro p hp
  rw [AddMonoidHom.comp_apply,chains_apply,hc,hc]
  exact hf (f.comp p) hp

theorem cycles_pull (a : Rep X A) (f : C(Y,X)) (c : Rep Y A)
    (hc : ∀ x y, c.rep x y = a.rep (f x) (f y)) (z : IntegralH1 Y) :
    cycles c z = cycles a (homology f z) :=
  ((exists_tracks a).choose_spec.pull f c hc).cycles_eq z

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
