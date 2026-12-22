CC ?= cc
AR ?= ar
WERROR ?= 0
CFLAGS := -std=c99 -O2 -fPIC -Wall -Wextra
ifeq ($(WERROR),1)
CFLAGS += -Werror
endif

SRCS := nmms_q01.c nmms_json_io.c nmms_json.c nmms_base.c nmms_core.c nmms_cert.c nmms_parse.c nmms_wire.c nmms.c
OBJS := $(SRCS:.c=.o)
HDRS := nmms.h nmms_internal.h

TARGET_SO := libnmms.so
TARGET_A := libnmms.a
TEST_BIN := nmms_test

.PHONY: all test clean

all: $(TARGET_SO) $(TARGET_A)

%.o: %.c $(HDRS)
	$(CC) $(CFLAGS) -c $< -o $@

$(TARGET_SO): $(OBJS)
	$(CC) $(CFLAGS) -shared -o $@ $(OBJS)

$(TARGET_A): $(OBJS)
	$(AR) rcs $@ $(OBJS)

$(TEST_BIN): nmms_test.c $(TARGET_A) $(HDRS)
	$(CC) $(CFLAGS) nmms_test.c $(TARGET_A) -o $@

test: $(TEST_BIN)
	./$(TEST_BIN)

clean:
	rm -f $(OBJS) $(TARGET_SO) $(TARGET_A) $(TEST_BIN)
