/-
  P ≠ NP and NP ≠ coNP in Relational Mathematics, Lean file 3 of 10: sites (Section 2).

  Site contexts, configurations, the determining principle σ̄ (Definition 2.2),
  presentations and outcomes (Definition 2.3), presented forms (Definition 2.4), and Lemmas 2.6, 2.7, 2.8 and 2.9.

  Sites are the elements of an arbitrary type `S` with decidable equality.
  (S1), unboundedly many sites (Axioms 0 and 5), is the hypothesis `∀ l : List S, ∃ s, s ∉ l`,
  used only in Lemmas 2.8 and 2.9 (c). (S2), locality or finite support (Axioms 4 and 8), cannot be a
  global axiom in Lean, whose logic has a choice operator; Lemma 2.8 therefore
  takes a finite support of the function F as a hypothesis, as its proof does.
-/
import PvsNP.Formula

set_option linter.unusedSectionVars false

namespace PvsNP

/-- The configuration `c` satisfies a literal of the clause `cl`. -/
def SatClause {α : Type} (c : α → Bool) (cl : Clause α) : Prop := ∃ l ∈ cl, c l.1 = l.2

/-- Definition 2.1. A site context: a finite set of sites and a set of clauses
on them, each of at most three literals, with a sound configuration. The two finite
sets are given by lists without repeats. A configuration is a map `S → Bool`, of
which only the values at the sites of the context matter. -/
structure SiteContext (S : Type) where
  sites : List S
  clauses : List (Clause S)
  sites_nodup : sites.Nodup
  clauses_nodup : clauses.Nodup
  clause_small : ∀ cl ∈ clauses, cl.length ≤ 3
  on_sites : ∀ cl ∈ clauses, ∀ l ∈ cl, l.1 ∈ sites
  has_sound : ∃ c : S → Bool, ∀ cl ∈ clauses, SatClause c cl

section general
variable {S : Type}

/-- The size of a site context: its number of sites. -/
def SiteContext.size (x : SiteContext S) : Nat := x.sites.length

/-- `c` is sound for `x`: it satisfies a literal of every clause. -/
def Sound (x : SiteContext S) (c : S → Bool) : Prop := ∀ cl ∈ x.clauses, SatClause c cl

/-- d ≤ c at every site of `x`, with 0 below 1. -/
def LeOn (x : SiteContext S) (d c : S → Bool) : Prop := ∀ s ∈ x.sites, d s = true → c s = true

/-- d and c are the same configuration of `x`. -/
def EqOn (x : SiteContext S) (d c : S → Bool) : Prop := ∀ s ∈ x.sites, d s = c s

/-- Definition 2.2: c ∈ σ̄(x), the sound configurations with no other sound
configuration below them. -/
def InSigma (x : SiteContext S) (c : S → Bool) : Prop :=
  Sound x c ∧ ∀ d, Sound x d → LeOn x d c → EqOn x d c

theorem sound_congr {x : SiteContext S} {c d : S → Bool} (h : EqOn x c d) (hc : Sound x c) :
    Sound x d := by
  intro cl hcl
  obtain ⟨l, hl, hcl'⟩ := hc cl hcl
  exact ⟨l, hl, by rw [← h l.1 (x.on_sites cl hcl l hl)]; exact hcl'⟩

/-- Definition 2.3: a presentation of `x` is a linear order of its sites,
written s₁ < s₂ < … < sₙ as the list `ord`. -/
structure Presentation (x : SiteContext S) where
  ord : List S
  nodup : ord.Nodup
  mem_iff : ∀ s, s ∈ ord ↔ s ∈ x.sites

theorem map_eq_iff_eqOn {x : SiteContext S} (o : Presentation x) {c d : S → Bool} :
    o.ord.map c = o.ord.map d ↔ EqOn x c d := by
  rw [List.map_inj_left]
  constructor
  · intro h s hs; exact h s ((o.mem_iff s).mpr hs)
  · intro h s hs; exact h s ((o.mem_iff s).mp hs)

/-- The question that fixes the next value in Definition 2.3: some sound
configuration takes the values `u` at the first `u.length` sites of the order. -/
def Q (x : SiteContext S) (o : Presentation x) (u : List Bool) : Prop :=
  ∃ c, Sound x c ∧ (o.ord.take u.length).map c = u

def satClauseB (c : S → Bool) (cl : Clause S) : Bool := cl.any (fun l => c l.1 == l.2)

def soundB (x : SiteContext S) (c : S → Bool) : Bool := x.clauses.all (satClauseB c)

theorem soundB_iff (x : SiteContext S) (c : S → Bool) : soundB x c = true ↔ Sound x c := by
  simp [soundB, satClauseB, Sound, SatClause]

theorem nodup_map_of_inj_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hf, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) h.2⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact h.1 (this ▸ hb)

theorem map_inj_of_inj_on {α β : Type} {f : α → β} :
    ∀ {l l' : List α}, (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) → l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', hf, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a (List.mem_cons_self ..) b (List.mem_cons_self ..) h.1,
      map_inj_of_inj_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) h.2]

/-! ### Permutations of the sites -/

/-- A permutation π of S, with its inverse. -/
structure Perm (S : Type) where
  f : S → S
  g : S → S
  gf : ∀ s, g (f s) = s
  fg : ∀ s, f (g s) = s

theorem Perm.f_inj (π : Perm S) {a b : S} (h : π.f a = π.f b) : a = b := by
  rw [← π.gf a, h, π.gf b]

def litMap (π : Perm S) (l : Lit S) : Lit S := (π.f l.1, l.2)

/-- π(x): the image of a site context under a permutation of the sites. -/
def Perm.ctx (π : Perm S) (x : SiteContext S) : SiteContext S where
  sites := x.sites.map π.f
  clauses := x.clauses.map (List.map (litMap π))
  sites_nodup := nodup_map_of_inj_on (fun _ _ _ _ h => π.f_inj h) x.sites_nodup
  clauses_nodup := nodup_map_of_inj_on (fun _ _ _ _ h => map_inj_of_inj_on (fun l _ l' _ h' => by
      simp only [litMap, Prod.mk.injEq] at h'
      exact Prod.ext (π.f_inj h'.1) h'.2) h) x.clauses_nodup
  clause_small := by
    intro cl hcl
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    simp [x.clause_small cl0 h0]
  on_sites := by
    intro cl hcl l hl
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨l0.1, x.on_sites cl0 h0 l0 hl0, rfl⟩
  has_sound := by
    obtain ⟨c, hc⟩ := x.has_sound
    refine ⟨fun s => c (π.g s), ?_⟩
    intro cl hcl
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨l, hl, hcl0⟩ := hc cl0 h0
    exact ⟨litMap π l, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [litMap, π.gf, hcl0]⟩

/-- π(c): the image of a configuration, π(c)(s) = c(π⁻¹ s). -/
def Perm.cfg (π : Perm S) (c : S → Bool) : S → Bool := fun s => c (π.g s)

theorem sound_perm (π : Perm S) (x : SiteContext S) (c : S → Bool) :
    Sound (π.ctx x) (π.cfg c) ↔ Sound x c := by
  constructor
  · intro h cl hcl
    obtain ⟨l, hl, hsat⟩ := h (cl.map (litMap π)) (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact ⟨l0, hl0, by simpa [Perm.cfg, litMap, π.gf] using hsat⟩
  · intro h cl hcl
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨l, hl, hsat⟩ := h cl0 h0
    exact ⟨litMap π l, List.mem_map.mpr ⟨l, hl, rfl⟩, by simpa [Perm.cfg, litMap, π.gf] using hsat⟩

theorem leOn_perm (π : Perm S) (x : SiteContext S) (d c : S → Bool) :
    LeOn (π.ctx x) (π.cfg d) (π.cfg c) ↔ LeOn x d c := by
  constructor
  · intro h s hs hd
    have := h (π.f s) (List.mem_map.mpr ⟨s, hs, rfl⟩) (by simpa [Perm.cfg, π.gf] using hd)
    simpa [Perm.cfg, π.gf] using this
  · intro h s hs hd
    obtain ⟨s0, h0, rfl⟩ := List.mem_map.mp hs
    simp only [Perm.cfg, π.gf] at hd ⊢
    exact h s0 h0 hd

theorem eqOn_perm (π : Perm S) (x : SiteContext S) (d c : S → Bool) :
    EqOn (π.ctx x) (π.cfg d) (π.cfg c) ↔ EqOn x d c := by
  constructor
  · intro h s hs
    have := h (π.f s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    simpa [Perm.cfg, π.gf] using this
  · intro h s hs
    obtain ⟨s0, h0, rfl⟩ := List.mem_map.mp hs
    simp only [Perm.cfg, π.gf]
    exact h s0 h0

/-- Lemma 2.7 (c): σ̄(π(x)) = π(σ̄(x)), so σ̄ depends on no labels. -/
theorem sigma_perm (π : Perm S) (x : SiteContext S) (c : S → Bool) :
    InSigma (π.ctx x) (π.cfg c) ↔ InSigma x c := by
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨(sound_perm π x c).mp hs, fun d hd hle => ?_⟩
    exact (eqOn_perm π x d c).mp
      (hmin _ ((sound_perm π x d).mpr hd) ((leOn_perm π x d c).mpr hle))
  · rintro ⟨hs, hmin⟩
    refine ⟨(sound_perm π x c).mpr hs, fun d hd hle => ?_⟩
    obtain ⟨d0, rfl⟩ : ∃ d0, π.cfg d0 = d :=
      ⟨fun s => d (π.f s), funext fun s => by simp [Perm.cfg, π.fg]⟩
    exact (eqOn_perm π x d0 c).mpr
      (hmin d0 ((sound_perm π x d0).mp hd) ((leOn_perm π x d0 c).mp hle))

end general

section dec
variable {S : Type} [DecidableEq S]

/-! ### Outcomes (Definition 2.3) -/

/-- All configurations of the sites in `l` (values elsewhere are 0). -/
def cfgs : List S → List (S → Bool)
  | [] => [fun _ => false]
  | s :: l => (cfgs l).flatMap (fun c =>
      [fun t => if t = s then false else c t, fun t => if t = s then true else c t])

theorem exists_cfgs (c : S → Bool) : ∀ l : List S, ∃ c' ∈ cfgs l, ∀ s ∈ l, c' s = c s
  | [] => ⟨fun _ => false, by simp [cfgs], by simp⟩
  | s :: l => by
    obtain ⟨c', hc', hag⟩ := exists_cfgs c l
    have key : ∀ t ∈ s :: l, (if t = s then c s else c' t) = c t := by
      intro t ht
      by_cases hts : t = s
      · subst hts; simp
      · rw [ite_neg' hts]
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h hts
        · exact hag t h
    cases hcs : c s with
    | false =>
      refine ⟨fun t => if t = s then false else c' t, ?_, ?_⟩
      · simp only [cfgs, List.mem_flatMap]
        exact ⟨c', hc', List.mem_cons_self ..⟩
      · intro t ht; have := key t ht; rw [hcs] at this; exact this
    | true =>
      refine ⟨fun t => if t = s then true else c' t, ?_, ?_⟩
      · simp only [cfgs, List.mem_flatMap]
        exact ⟨c', hc', List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · intro t ht; have := key t ht; rw [hcs] at this; exact this

/-- A decision procedure for the question `Q` (it tries every configuration). -/
def decQ (x : SiteContext S) (o : Presentation x) (u : List Bool) : Bool :=
  (cfgs x.sites).any (fun c => soundB x c && ((o.ord.take u.length).map c == u))

theorem decQ_iff (x : SiteContext S) (o : Presentation x) (u : List Bool) :
    decQ x o u = true ↔ Q x o u := by
  unfold decQ Q
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, _, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨c, (soundB_iff x c).mp h.1, h.2⟩
  · rintro ⟨c, hs, hu⟩
    obtain ⟨c', hc', hag⟩ := exists_cfgs c x.sites
    refine ⟨c', hc', ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨(soundB_iff x c').mpr (sound_congr (fun s hs => (hag s hs).symm) hs), ?_⟩
    have : (o.ord.take u.length).map c' = (o.ord.take u.length).map c :=
      List.map_congr_left (fun s hs => hag s ((o.mem_iff s).mp (List.mem_of_mem_take hs)))
    rw [this]; exact hu

/-- w(y*(x,<)): the values of the outcome at s₁, …, sₙ, fixed site by site by
the rule of Definition 2.3 with the question `Q`. -/
def outcomeWord (x : SiteContext S) (o : Presentation x) : List Bool :=
  greedy (decQ x o) o.ord.length []

/-- The outcome y*(x,<) as a configuration: its value at sᵢ is the i-th value. -/
def outcome (x : SiteContext S) (o : Presentation x) : S → Bool :=
  fun s => ((outcomeWord x o)[pos s o.ord]?).getD false

theorem outcomeWord_length (x : SiteContext S) (o : Presentation x) :
    (outcomeWord x o).length = o.ord.length := by
  simp [outcomeWord, greedy_length]

/-- w(y*(x,<)) = c(s₁)…c(sₙ) for c = y*(x,<). -/
theorem map_outcome (x : SiteContext S) (o : Presentation x) :
    o.ord.map (outcome x o) = outcomeWord x o :=
  map_pos_eq o.nodup (outcomeWord_length x o)

/-- The strings w(c) of the sound configurations c. -/
def GoodS (x : SiteContext S) (o : Presentation x) (w : List Bool) : Prop :=
  ∃ c, Sound x c ∧ o.ord.map c = w

theorem goodS_length (x : SiteContext S) (o : Presentation x) :
    ∀ w, GoodS x o w → w.length = o.ord.length := by
  rintro w ⟨c, _, rfl⟩; simp

theorem q_iff (x : SiteContext S) (o : Presentation x) (u : List Bool) :
    decQ x o u = true ↔ ∃ w, GoodS x o w ∧ u <+: w := by
  rw [decQ_iff]
  constructor
  · rintro ⟨c, hs, hu⟩
    refine ⟨o.ord.map c, ⟨c, hs, rfl⟩, ?_⟩
    rw [List.prefix_iff_eq_take]
    rw [← List.map_take]
    exact hu.symm
  · rintro ⟨w, ⟨c, hs, rfl⟩, hu⟩
    refine ⟨c, hs, ?_⟩
    rw [List.map_take]
    exact (List.prefix_iff_eq_take.mp hu).symm

/-- Lemma 2.6, first half: the outcome y*(x,<) is sound. -/
theorem outcome_sound (x : SiteContext S) (o : Presentation x) : Sound x (outcome x o) := by
  obtain ⟨c, hc⟩ := x.has_sound
  obtain ⟨c', hc', heq⟩ := greedy_good (decQ x o) (GoodS x o) o.ord.length (goodS_length x o)
    (q_iff x o) o.ord.length [] (by simp) ⟨o.ord.map c, ⟨c, hc, rfl⟩, List.nil_prefix⟩
  have : o.ord.map c' = o.ord.map (outcome x o) := by
    rw [map_outcome]; exact heq
  exact sound_congr ((map_eq_iff_eqOn o).mp this) hc'

/-- Lemma 2.6, second half: y*(x,<) precedes every other sound configuration under <. -/
theorem outcome_precedes (x : SiteContext S) (o : Presentation x) (d : S → Bool) (hd : Sound x d)
    (hne : o.ord.map d ≠ o.ord.map (outcome x o)) :
    LexLt (o.ord.map (outcome x o)) (o.ord.map d) := by
  rw [map_outcome] at hne ⊢
  exact greedy_least (decQ x o) (GoodS x o) o.ord.length (goodS_length x o) (q_iff x o)
    o.ord.length [] (by simp) _ ⟨d, hd, rfl⟩ List.nil_prefix hne

/-! ### Lemma 2.7 -/

/-- Lemma 2.7 (a): y*(x,<) belongs to σ̄(x). -/
theorem outcome_mem_sigma (x : SiteContext S) (o : Presentation x) : InSigma x (outcome x o) := by
  refine ⟨outcome_sound x o, fun d hd hle => ?_⟩
  by_cases h : o.ord.map d = o.ord.map (outcome x o)
  · exact (map_eq_iff_eqOn o).mp h
  · exfalso
    obtain ⟨p, u', v', h1, h2⟩ := lexLt_witness (outcome_precedes x o d hd h)
    have e1 := congrArg (fun l => l[p.length]?) h1
    have e2 := congrArg (fun l => l[p.length]?) h2
    simp only [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero] at e1 e2
    cases hs : o.ord[p.length]? with
    | none => rw [hs] at e1; cases e1
    | some s =>
      rw [hs] at e1 e2
      simp only [Option.map_some, Option.some.injEq] at e1 e2
      have hsm : s ∈ x.sites := (o.mem_iff s).mp (List.mem_of_getElem? hs)
      have := hle s hsm e2
      rw [e1] at this; cases this

/-- The presentation that lists the sites where `m` takes 0 before those where it takes 1. -/
def zerosFirst (x : SiteContext S) (m : S → Bool) : Presentation x where
  ord := x.sites.filter (fun s => !m s) ++ x.sites.filter (fun s => m s)
  nodup := by
    apply List.pairwise_append.mpr
    refine ⟨x.sites_nodup.sublist List.filter_sublist,
      x.sites_nodup.sublist List.filter_sublist, ?_⟩
    intro a ha b hb hab
    subst hab
    simp [List.mem_filter] at ha hb
    rw [ha.2] at hb; cases hb.2
  mem_iff := by
    intro s
    simp only [List.mem_append, List.mem_filter]
    cases m s <;> simp

/-- Lemma 2.7 (b): every member of σ̄(x) is y*(x,<) for some presentation <. -/
theorem sigma_is_outcome (x : SiteContext S) (m : S → Bool) (hm : InSigma x m) :
    ∃ o : Presentation x, EqOn x (outcome x o) m := by
  refine ⟨zerosFirst x m, ?_⟩
  by_cases h : (zerosFirst x m).ord.map (outcome x (zerosFirst x m)) = (zerosFirst x m).ord.map m
  · exact (map_eq_iff_eqOn _).mp h
  · have hlt := outcome_precedes x (zerosFirst x m) m hm.1 (Ne.symm h)
    let zs := x.sites.filter (fun s => !m s)
    let os := x.sites.filter (fun s => m s)
    have hz : zs.map m = List.replicate zs.length false := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      have := (List.mem_filter.mp hs).2
      simpa using this
    have hord : (zerosFirst x m).ord = zs ++ os := rfl
    simp only [hord, List.map_append] at hlt
    rw [hz] at hlt
    obtain ⟨a', ha'⟩ := lexLt_replicate _ hlt
    have hzs := (List.append_inj ha' (by simp)).1
    have hv : ∀ s ∈ zs, outcome x (zerosFirst x m) s = false := by
      intro s hs
      have : outcome x (zerosFirst x m) s ∈ zs.map (outcome x (zerosFirst x m)) :=
        List.mem_map.mpr ⟨s, hs, rfl⟩
      rw [hzs] at this
      exact List.eq_of_mem_replicate this
    have hle : LeOn x (outcome x (zerosFirst x m)) m := by
      intro s hs hvs
      cases hms : m s with
      | true => rfl
      | false =>
        have : s ∈ zs := List.mem_filter.mpr ⟨hs, by simp [hms]⟩
        rw [hv s this] at hvs; cases hvs
    exact hm.2 _ (outcome_sound x _) hle

/-! ### Lemma 2.8 -/

/-- Two site contexts are the same object: the same set of sites and the
same set of clauses, each clause a set of literals. -/
def SameCtx (x y : SiteContext S) : Prop :=
  (∀ s, s ∈ x.sites ↔ s ∈ y.sites) ∧
  (∀ cl ∈ x.clauses, ∃ cl' ∈ y.clauses, ∀ l, l ∈ cl ↔ l ∈ cl') ∧
  (∀ cl ∈ y.clauses, ∃ cl' ∈ x.clauses, ∀ l, l ∈ cl ↔ l ∈ cl')

/-- The permutation exchanging `a` and `b`. -/
def swap (a b : S) : Perm S where
  f := fun s => if s = a then b else if s = b then a else s
  g := fun s => if s = a then b else if s = b then a else s
  gf := by
    intro s
    by_cases h1 : s = a
    · subst h1; by_cases h2 : b = s <;> simp [h2]
    · by_cases h2 : s = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  fg := by
    intro s
    by_cases h1 : s = a
    · subst h1; by_cases h2 : b = s <;> simp [h2]
    · by_cases h2 : s = b
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- The site context with the sites a, b and the one clause {(a, 1), (b, 1)}. -/
def pairCtx (a b : S) (hab : a ≠ b) : SiteContext S where
  sites := [a, b]
  clauses := [[(a, true), (b, true)]]
  sites_nodup := by simp [hab]
  clauses_nodup := by simp
  clause_small := by simp
  on_sites := by simp
  has_sound := ⟨fun _ => true, by simp [SatClause]⟩

/-- Lemma 2.8 (an outcome needs a presentation; uses (S1) and (S2)). Let F assign to each
site context x a configuration F(x). Suppose F is a function of x as a set
(`hF`), that the finite set of sites `E` supports F (`hE`: π(F) = F for every
permutation π fixing each site of E, (S2)), and that there are unboundedly many
sites (`hinf`, (S1)). Then F(x) ∉ σ̄(x) for some site context x. -/
theorem no_selector
    (hinf : ∀ l : List S, ∃ s, s ∉ l)
    (F : SiteContext S → S → Bool)
    (hF : ∀ x y, SameCtx x y → EqOn x (F x) (F y))
    (E : List S)
    (hE : ∀ π : Perm S, (∀ s ∈ E, π.f s = s) → ∀ x, EqOn (π.ctx x) (F (π.ctx x)) (π.cfg (F x))) :
    ∃ x, ¬ InSigma x (F x) := by
  obtain ⟨a, ha⟩ := hinf E
  obtain ⟨b, hb⟩ := hinf (a :: E)
  have hab : a ≠ b := fun h => hb (h ▸ List.mem_cons_self ..)
  have hbE : b ∉ E := fun h => hb (List.mem_cons_of_mem _ h)
  refine ⟨pairCtx a b hab, fun hσ => ?_⟩
  have hfix : ∀ s ∈ E, (swap a b).f s = s := by
    intro s hs
    have h1 : s ≠ a := fun h => ha (h ▸ hs)
    have h2 : s ≠ b := fun h => hbE (h ▸ hs)
    simp [swap, h1, h2]
  have hfa : (swap a b).f a = b := by simp [swap]
  have hfb : (swap a b).f b = a := by simp [swap, Ne.symm hab]
  have hga : (swap a b).g a = b := by simp [swap]
  have hsame : SameCtx (pairCtx a b hab) ((swap a b).ctx (pairCtx a b hab)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      simp only [Perm.ctx, pairCtx, List.map_cons, List.map_nil, hfa, hfb, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.comm
    · intro cl hcl
      simp only [pairCtx, List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      refine ⟨[(b, true), (a, true)], ?_, ?_⟩
      · simp [Perm.ctx, pairCtx, litMap, hfa, hfb]
      · intro l; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm
    · intro cl hcl
      simp only [Perm.ctx, pairCtx, List.map_cons, List.map_nil, litMap, hfa, hfb, List.mem_cons,
        List.not_mem_nil, or_false] at hcl
      subst hcl
      refine ⟨[(a, true), (b, true)], by simp [pairCtx], ?_⟩
      intro l; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm
  have ha_mem : a ∈ (pairCtx a b hab).sites := by simp [pairCtx]
  have hb_mem : b ∈ (pairCtx a b hab).sites := by simp [pairCtx]
  have ha_mem' : a ∈ ((swap a b).ctx (pairCtx a b hab)).sites := by
    simp [Perm.ctx, pairCtx, hfa, hfb]
  have e1 := hF _ _ hsame a ha_mem
  have e2 := hE (swap a b) hfix (pairCtx a b hab) a ha_mem'
  have hab' : F (pairCtx a b hab) a = F (pairCtx a b hab) b := by
    rw [e1, e2]; simp only [Perm.cfg, hga]
  obtain ⟨l, hl, hsat⟩ := hσ.1 [(a, true), (b, true)] (by simp [pairCtx])
  have hFa : F (pairCtx a b hab) a = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hsat
    · rw [hab']; exact hsat
  let d : S → Bool := fun s => decide (s = a)
  have hd : Sound (pairCtx a b hab) d := by
    intro cl hcl
    simp only [pairCtx, List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    exact ⟨(a, true), by simp, by simp [d]⟩
  have hle : LeOn (pairCtx a b hab) d (F (pairCtx a b hab)) := by
    intro s _ hds
    have : s = a := by simpa [d] using hds
    subst this; exact hFa
  have key := hσ.2 d hd hle b hb_mem
  have hdb : d b = false := by simp [d, Ne.symm hab]
  rw [hdb, ← hab', hFa] at key
  cases key

/-! ### Presented forms and Lemma 2.9 -/

/-- The renaming of Definition 2.4: the site sᵢ (at position i − 1 of the order) becomes i. -/
def renameLit (ord : List S) (l : Lit S) : Lit Nat := (pos l.1 ord + 1, l.2)

/-- The presented form ⟨x, <⟩ (Definition 2.4). -/
def presented (x : SiteContext S) (o : Presentation x) : Formula :=
  ⟨o.ord.length, x.clauses.map (List.map (renameLit o.ord))⟩

theorem satLit_rename {x : SiteContext S} (o : Presentation x) (c : S → Bool) (l : Lit S)
    (hl : l.1 ∈ o.ord) : SatLit (o.ord.map c) (renameLit o.ord l) ↔ c l.1 = l.2 := by
  simp [SatLit, renameLit, List.getElem?_map, getElem?_pos hl]

/-- Lemma 2.9 (a): c is sound for x exactly when w(c) satisfies ⟨x, <⟩. -/
theorem sound_iff_satisfies (x : SiteContext S) (o : Presentation x) (c : S → Bool) :
    Sound x c ↔ Satisfies (o.ord.map c) (presented x o) := by
  constructor
  · intro h
    refine ⟨by simp [presented], fun cl hcl => ?_⟩
    obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨l, hl, hsat⟩ := h cl0 h0
    exact ⟨renameLit o.ord l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (satLit_rename o c l ((o.mem_iff _).mpr (x.on_sites cl0 h0 l hl))).mpr hsat⟩
  · intro h cl hcl
    obtain ⟨l', hl', hsat⟩ := h.2 (cl.map (renameLit o.ord)) (List.mem_map.mpr ⟨cl, hcl, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨l, hl, (satLit_rename o c l ((o.mem_iff _).mpr (x.on_sites cl hcl l hl))).mp hsat⟩

/-- Lemma 2.9 (a): c ↦ w(c) reaches every string in {0,1}ⁿ ... -/
theorem word_surj {x : SiteContext S} (o : Presentation x) (w : List Bool)
    (hw : w.length = o.ord.length) : ∃ c, o.ord.map c = w :=
  ⟨fun s => (w[pos s o.ord]?).getD false, map_pos_eq o.nodup hw⟩

/-- ... and is one to one on configurations of x. -/
theorem word_inj {x : SiteContext S} (o : Presentation x) {c d : S → Bool}
    (h : o.ord.map c = o.ord.map d) : EqOn x c d :=
  (map_eq_iff_eqOn o).mp h

/-- Lemma 2.9 (a): ⟨x, <⟩ is satisfiable. -/
theorem presented_satisfiable (x : SiteContext S) (o : Presentation x) :
    Satisfiable (presented x o) := by
  obtain ⟨c, hc⟩ := x.has_sound
  exact ⟨o.ord.map c, (sound_iff_satisfies x o c).mp hc⟩

/-- Lemma 2.9 (b): w(y*(x,<)) = y*(⟨x,<⟩). -/
theorem outcome_word_eq (x : SiteContext S) (o : Presentation x) :
    o.ord.map (outcome x o) = ystar (presented x o) := by
  rw [map_outcome]
  unfold outcomeWord ystar
  have hq : ∀ u, decQ x o u = decQW (presented x o) u := by
    intro u
    apply Bool.eq_iff_iff.mpr
    rw [q_iff, decQW_iff]
    constructor
    · rintro ⟨w, ⟨c, hc, rfl⟩, hu⟩
      exact ⟨o.ord.map c, (sound_iff_satisfies x o c).mp hc, hu⟩
    · rintro ⟨w, hw, hu⟩
      obtain ⟨c, rfl⟩ := word_surj o w (by rw [hw.1]; rfl)
      exact ⟨o.ord.map c, ⟨c, (sound_iff_satisfies x o c).mpr hw, rfl⟩, hu⟩
  rw [greedy_congr hq]
  rfl

theorem presented_wf (x : SiteContext S) (o : Presentation x) : (presented x o).WF := by
  intro cl hcl
  obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
  refine ⟨by simp [x.clause_small cl0 h0], fun l hl => ?_⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  have := pos_lt ((o.mem_iff _).mpr (x.on_sites cl0 h0 l0 hl0))
  simp only [renameLit, presented]
  exact ⟨by omega, by omega⟩

theorem presented_nodup (x : SiteContext S) (o : Presentation x) : (presented x o).cls.Nodup := by
  apply nodup_map_of_inj_on _ x.clauses_nodup
  intro cl hcl cl' hcl' h
  apply map_inj_of_inj_on _ h
  intro l hl l' hl' hll
  simp only [renameLit, Prod.mk.injEq] at hll
  exact Prod.ext (pos_inj ((o.mem_iff _).mpr (x.on_sites cl hcl l hl))
    ((o.mem_iff _).mpr (x.on_sites cl' hcl' l' hl')) (by omega)) hll.2

theorem presented_n (x : SiteContext S) (o : Presentation x) : (presented x o).n = o.ord.length :=
  rfl

theorem exists_distinct (hinf : ∀ l : List S, ∃ s, s ∉ l) :
    ∀ n : Nat, ∃ t : List S, t.length = n ∧ t.Nodup
  | 0 => ⟨[], rfl, List.nodup_nil⟩
  | n + 1 => by
    obtain ⟨t, ht, hn⟩ := exists_distinct hinf n
    obtain ⟨s, hs⟩ := hinf t
    exact ⟨s :: t, by simp [ht], List.nodup_cons.mpr ⟨hs, hn⟩⟩

/-- Lemma 2.9 (c), using (S1): every satisfiable formula, with its
clauses listed without repeats, is ⟨x, <⟩ for some site context x and presentation <. -/
theorem presented_surj (hinf : ∀ l : List S, ∃ s, s ∉ l) (φ : Formula) (hwf : φ.WF)
    (hnd : φ.cls.Nodup) (hsat : Satisfiable φ) :
    ∃ (x : SiteContext S) (o : Presentation x), presented x o = φ := by
  obtain ⟨t, ht, htn⟩ := exists_distinct hinf φ.n
  obtain ⟨s0, _⟩ := hinf []
  let r : Lit Nat → Lit S := fun l => (t.getD (l.1 - 1) s0, l.2)
  have hget : ∀ i, 1 ≤ i → i ≤ φ.n → t[i - 1]? = some (t.getD (i - 1) s0) := by
    intro i h1 h2
    have : i - 1 < t.length := by omega
    simp [List.getElem?_eq_getElem this, List.getD_eq_getElem?_getD]
  have hmem : ∀ i, 1 ≤ i → i ≤ φ.n → t.getD (i - 1) s0 ∈ t := fun i h1 h2 =>
    List.mem_of_getElem? (hget i h1 h2)
  have hpos : ∀ i, 1 ≤ i → i ≤ φ.n → pos (t.getD (i - 1) s0) t = i - 1 := fun i h1 h2 =>
    pos_of_getElem? htn (hget i h1 h2)
  obtain ⟨w, hw⟩ := hsat
  let x : SiteContext S := {
    sites := t
    clauses := φ.cls.map (List.map r)
    sites_nodup := htn
    clauses_nodup := by
      apply nodup_map_of_inj_on _ hnd
      intro cl hcl cl' hcl' h
      apply map_inj_of_inj_on _ h
      intro l hl l' hl' hll
      simp only [r, Prod.mk.injEq] at hll
      have a1 := (hwf cl hcl).2 l hl
      have a2 := (hwf cl' hcl').2 l' hl'
      have := congrArg (fun s => pos s t) hll.1
      simp only [hpos _ a1.1 a1.2, hpos _ a2.1 a2.2] at this
      exact Prod.ext (by omega) hll.2
    clause_small := by
      intro cl hcl
      obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
      simp [(hwf cl0 h0).1]
    on_sites := by
      intro cl hcl l hl
      obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      have a := (hwf cl0 h0).2 l0 hl0
      exact hmem _ a.1 a.2
    has_sound := by
      refine ⟨fun s => (w[pos s t]?).getD false, ?_⟩
      intro cl hcl
      obtain ⟨cl0, h0, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨l, hl, hsat⟩ := hw.2 cl0 h0
      have a := (hwf cl0 h0).2 l hl
      refine ⟨r l, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
      simp only [r, hpos _ a.1 a.2, hsat.2]
      rfl }
  let o : Presentation x := ⟨t, htn, fun _ => Iff.rfl⟩
  refine ⟨x, o, ?_⟩
  cases φ with
  | mk n cls =>
    simp only [presented, Formula.mk.injEq]
    refine ⟨ht, ?_⟩
    show (cls.map (List.map r)).map (List.map (renameLit t)) = cls
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cls]
    apply List.map_congr_left
    intro cl hcl
    simp only [Function.comp, List.map_map]
    conv => rhs; rw [← List.map_id cl]
    apply List.map_congr_left
    intro l hl
    have a := (hwf cl hcl).2 l hl
    simp only [Function.comp, renameLit, r, id]
    rw [hpos _ a.1 a.2]
    exact Prod.ext (by simp; omega) rfl

end dec

end PvsNP
