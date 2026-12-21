"""Check both guest cursors and the opening windows before emitting descriptors."""
from schedule import Descriptors, ScalarSchedule
from generate import opening_constants


class Schedule(Descriptors):
    def __init__(self, layout, schedule):
        self.layout, self.schedule = layout, schedule
        self.slots = layout["keccak"]["slots"].bit_length()-1
        self.last = min(40-layout["base"], 31-self.slots)
        self.rows, self.columns = [], {}
        schedule.update(min_depth=4, max_depth=23, profiles=[
            [[v[k] for k in ("columns","rate","folds","agreement","queries","slack")]
             for v in row["levels"]] for row in schedule["rows"]])
        for d, (row, profile) in enumerate(zip(schedule["rows"],schedule["profiles"]),4):
            guest = row["guest"]
            s = ScalarSchedule(d, profile, layout, schedule["layer_widths"])
            assert d == row["p"] == guest["depth"] and row["mu"] == d+17
            assert (s.whir, s.length, s.count) == (guest["whir_start"], guest["stream_end"], guest["guest_draw_end"])
            assert s.length == row["verifier"]["stream"]
            assert [event[2] for phase in s.phases() for event in phase] == list(range(s.count))
            t = opening_constants(profile, schedule, d)
            assert t["LIG_CAP_DEPTH"] == guest["caps"] and t["LIG_SQUEEZES"] == guest["draws"]
            assert t["LIG_POS_OFF"] + t["LIG_POS_TOTAL"] == guest["cursors"]
            for j, level in enumerate(row["levels"]):
                h, c = level["height"], level["cap_depth"]
                assert h == t["LIG_TREE_DEPTH"][j] == d+12-j and c == guest["caps"][j]
                assert 2 <= c <= 8 and h-c in (6,12,18,24,30) and 192 % h <= 28
                assert level["queries"] < 256 and level["draws"] == guest["draws"][j]
                assert level["leaf_words"] == 2*t["LIG_LEAF_CELLS"][j]
                assert [level["position"],level["end"]] == guest["cursors"][j:j+2]
            if d <= self.last:
                self.rows.append(s)
